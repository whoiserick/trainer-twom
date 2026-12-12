// dllmain_safe_x64.cpp
#define _CRT_SECURE_NO_WARNINGS
#include <Windows.h>
#include <d3d9.h>
#include <psapi.h>
#include <MinHook.h>
#include <cstdio>
#include <cstdarg>
#include <cstdint>
#include <cstring>

#include "imgui.h"
#include "backends/imgui_impl_dx9.h"
#include "backends/imgui_impl_win32.h"

#pragma comment(lib, "d3d9.lib")
#pragma comment(lib, "psapi.lib")

extern IMGUI_IMPL_API LRESULT ImGui_ImplWin32_WndProcHandler(HWND hWnd, UINT msg, WPARAM wParam, LPARAM lParam);

// ---------------- logging ----------------
static FILE* g_log = nullptr;
static void Log(const char* fmt, ...)
{
    if (!g_log) {
        CreateDirectoryA("C:\\Temp", NULL);
        fopen_s(&g_log, "C:\\Temp\\trainer_log.txt", "a");
    }
    if (!g_log) return;
    va_list ap;
    va_start(ap, fmt);
    vfprintf(g_log, fmt, ap);
    fprintf(g_log, "\n");
    fflush(g_log);
    va_end(ap);
}

// ---------------- helpers ----------------
static uintptr_t PatternScanModule(const char* pattern, const char* mask, HMODULE hModule)
{
    MODULEINFO mInfo = {};
    if (!GetModuleInformation(GetCurrentProcess(), hModule, &mInfo, sizeof(MODULEINFO))) {
        Log("PatternScanModule: GetModuleInformation failed");
        return 0;
    }

    uint8_t* base = reinterpret_cast<uint8_t*>(mInfo.lpBaseOfDll);
    size_t size = static_cast<size_t>(mInfo.SizeOfImage);
    size_t patLen = strlen(mask);

    for (size_t i = 0; i + patLen <= size; ++i) {
        bool ok = true;
        for (size_t j = 0; j < patLen; ++j) {
            if (mask[j] == 'x' && pattern[j] != *(char*)(base + i + j)) { ok = false; break; }
        }
        if (ok) return reinterpret_cast<uintptr_t>(base + i);
    }
    return 0;
}

static bool IsAddressInModule(uintptr_t addr, HMODULE hModule)
{
    MODULEINFO mInfo = {};
    if (!GetModuleInformation(GetCurrentProcess(), hModule, &mInfo, sizeof(MODULEINFO))) return false;
    uintptr_t base = reinterpret_cast<uintptr_t>(mInfo.lpBaseOfDll);
    return (addr >= base && addr < base + (uintptr_t)mInfo.SizeOfImage);
}

static bool IsRegionWritableExecutable(uintptr_t addr, SIZE_T len)
{
    MEMORY_BASIC_INFORMATION mbi;
    if (!VirtualQuery((LPCVOID)addr, &mbi, sizeof(mbi))) return false;
    // check committed and at least read/write
    if (mbi.State != MEM_COMMIT) return false;
    // we'll allow RW or RX since code pages are often RX
    return true;
}

static void WritePatchSafe_NoExpectedCheck(uintptr_t addr, const uint8_t* patch, size_t len)
{
    if (!addr) { Log("WritePatchSafe_NoExpectedCheck: addr==0"); return; }
    if (!IsRegionWritableExecutable(addr, len)) {
        Log("WritePatchSafe_NoExpectedCheck: region not committed/executable at %p", (void*)addr);
        return;
    }
    DWORD old = 0;
    if (!VirtualProtect((LPVOID)addr, len, PAGE_EXECUTE_READWRITE, &old)) {
        Log("VirtualProtect failed: %u", GetLastError());
        return;
    }
    memcpy((void*)addr, patch, len);
    VirtualProtect((LPVOID)addr, len, old, &old);
    Log("Patched %zu bytes @ %p", len, (void*)addr);
}

static void RestoreBytesSafe(uintptr_t addr, const uint8_t* orig, size_t len)
{
    if (!addr) { Log("RestoreBytesSafe: addr==0"); return; }
    DWORD old = 0;
    if (!VirtualProtect((LPVOID)addr, len, PAGE_EXECUTE_READWRITE, &old)) {
        Log("Restore VirtualProtect failed: %u", GetLastError());
        return;
    }
    memcpy((void*)addr, orig, len);
    VirtualProtect((LPVOID)addr, len, old, &old);
    Log("Restored %zu bytes @ %p", len, (void*)addr);
}

// ---------------- DX9 hook ----------------
typedef HRESULT(__stdcall* tEndScene)(LPDIRECT3DDEVICE9 pDevice);
typedef HRESULT(__stdcall* tReset)(LPDIRECT3DDEVICE9 pDevice, D3DPRESENT_PARAMETERS* pPresentationParameters);
static tEndScene oEndScene = nullptr;
static tReset oReset = nullptr;
static HWND g_hWnd = nullptr;
static WNDPROC g_oWndProc = nullptr;
static bool g_Initialized = false;
static bool g_ShowMenu = true;

// ---------------- GodMode (deferred) ----------------
static uintptr_t g_GodModeAddr = 0;
static uint8_t g_GodModeOrig[7] = { 0x0F,0xB6,0x81,0xC6,0x02,0x00,0x00 };
static uint8_t g_GodModePatch[7] = { 0xB8,0x01,0x00,0x00,0x00,0xC3,0x90 };
static bool g_GodModeEnabled = false;

// ---------------- CT table features ----------------
// Signatures and offsets below come from "This War of Mine.CT" (6.0.0 GOG).
static uintptr_t g_ConsoleFlag = 0, g_CheatFlag = 0, g_TimeMultiplier = 0;
static uint8_t g_ConsoleOriginal = 0, g_CheatOriginal = 0;
static float g_TimeOriginal = 3.0f;
static bool g_CheatKeysEnabled = false, g_TacticalModeEnabled = false;

static bool ResolveCheatGlobals()
{
    if (g_ConsoleFlag && g_CheatFlag && g_TimeMultiplier) return true;
    HMODULE h = GetModuleHandleA("This War of Mine.exe");
    if (!h) return false;
    uintptr_t flags = PatternScanModule("\x83\x3D\x00\x00\x00\x00\x02\x0F\x85", "xx????xxx", h);
    uintptr_t time = PatternScanModule("\xF3\x0F\x10\x0D\x00\x00\x00\x00\xE9\x00\x00\x00\x00\xC3", "xxxx????x????x", h);
    if (!flags || !time) return false;
    g_ConsoleFlag = flags + 7 + *(int32_t*)(flags + 2);
    // The CT resolves a second RIP-relative flag at aobGetFlags+0x0E,
    // with its displacement at +0x0F (not the JNE displacement at +9).
    g_CheatFlag = flags + 14 + *(int32_t*)(flags + 15);
    g_TimeMultiplier = time + 8 + *(int32_t*)(time + 4);
    memcpy(&g_ConsoleOriginal, (void*)g_ConsoleFlag, 1);
    memcpy(&g_CheatOriginal, (void*)g_CheatFlag, 1);
    memcpy(&g_TimeOriginal, (void*)g_TimeMultiplier, sizeof(g_TimeOriginal));
    return true;
}

static bool ToggleCheatKeys(bool enable)
{
    if (!ResolveCheatGlobals()) return false;
    const uint8_t console = enable ? 2 : g_ConsoleOriginal;
    const uint8_t cheat = enable ? 1 : g_CheatOriginal;
    WritePatchSafe_NoExpectedCheck(g_ConsoleFlag, &console, 1);
    WritePatchSafe_NoExpectedCheck(g_CheatFlag, &cheat, 1);
    g_CheatKeysEnabled = enable;
    return true;
}

static bool ToggleTacticalMode(bool enable)
{
    if (!ResolveCheatGlobals()) return false;
    const float value = enable ? 0.1f : g_TimeOriginal;
    WritePatchSafe_NoExpectedCheck(g_TimeMultiplier, (const uint8_t*)&value, sizeof(value));
    g_TacticalModeEnabled = enable;
    return true;
}

// The CT script injects at aobBackSize.  We replace complete instructions
// (13 bytes), replay them in a private executable stub, and then resume.
static uintptr_t g_BackpackAddr = 0;
static uint8_t g_BackpackOriginal[13]{};
static void* g_BackpackStub = nullptr;
static bool g_BackpackEnabled = false;

static bool ToggleBackpack(bool enable)
{
    if (!enable) {
        if (g_BackpackAddr && g_BackpackEnabled) RestoreBytesSafe(g_BackpackAddr, g_BackpackOriginal, sizeof(g_BackpackOriginal));
        if (g_BackpackStub) { VirtualFree(g_BackpackStub, 0, MEM_RELEASE); g_BackpackStub = nullptr; }
        g_BackpackEnabled = false; return true;
    }
    HMODULE h = GetModuleHandleA("This War of Mine.exe");
    if (!h) return false;
    if (!g_BackpackAddr) {
        const char sig[] = "\x8B\x4A\x70\x89\x48\x44\x49\x8B\x4E\x28\x48\x8B\x11";
        g_BackpackAddr = PatternScanModule(sig, "xxxxxxxxxxxxx", h);
        if (!g_BackpackAddr) return false;
        memcpy(g_BackpackOriginal, (void*)g_BackpackAddr, sizeof(g_BackpackOriginal));
    }
    if (!g_BackpackStub) {
        g_BackpackStub = VirtualAlloc(nullptr, 64, MEM_RESERVE | MEM_COMMIT, PAGE_EXECUTE_READWRITE);
        if (!g_BackpackStub) return false;
        uint8_t* code = (uint8_t*)g_BackpackStub; size_t n = 0;
        const uint8_t force99[] = { 0xC7, 0x42, 0x70, 0x63, 0x00, 0x00, 0x00 };
        memcpy(code + n, force99, sizeof(force99)); n += sizeof(force99);
        memcpy(code + n, g_BackpackOriginal, sizeof(g_BackpackOriginal)); n += sizeof(g_BackpackOriginal);
        code[n++] = 0x48; code[n++] = 0xB8;
        uintptr_t resume = g_BackpackAddr + sizeof(g_BackpackOriginal); memcpy(code + n, &resume, sizeof(resume)); n += sizeof(resume);
        code[n++] = 0xFF; code[n++] = 0xE0; // jmp rax
    }
    uint8_t detour[13] = { 0x48, 0xB8 };
    uintptr_t destination = (uintptr_t)g_BackpackStub; memcpy(detour + 2, &destination, sizeof(destination));
    detour[10] = 0xFF; detour[11] = 0xE0; detour[12] = 0x90;
    WritePatchSafe_NoExpectedCheck(g_BackpackAddr, detour, sizeof(detour));
    g_BackpackEnabled = true; return true;
}

// CT: aobAddItem = 44 0F 42 C0 48 03 D3.  The game's I-key routine reaches
// this point once per candidate item.  The hook retains only the selected
// item and supplies the requested quantity in r8d, just as the CT does.
static const char* const g_ItemNames[] = {
    "Pistol","Shotgun","Knife","Machinegun","SniperRifle","Wood","Materials","MedIngredients","Sugar","Tobacco","Parts","WeaponParts","Detergents","GunPowder","Plants","ContainerBig","Blade","ContainerSmall","Coffee","ElectricParts","Fluorescent","HeaterPart","Speaker","BasicTools","AdvancedTools","GunsmithTools","DismantlingTools_DEPRECATED","Pistol_broken","Vest_broken","Guitar_broken","Helmet_broken","Machinegun_broken","Shotgun_broken","ConductPass","KarelNote","WS2_BroadcastingRadioParts","WS2_PhotoAlbum","WS3_HeritageItem1","WS3_HeritageItem2","WS3_Wrench","WS3_TruckFuel","WS3_CarEngineParts","Battery","Water","Filter","Snow","HeaterFuel","FoodScraps","StaleFood","RawFood","CannedFood","CookedFood","CookedFood2","JaredFood","Vegetables","Hooch","Bandages","Alcohol","Ammo","ShotgunAmmo","RifleAmmo","PistolShells","Meds","HerbalMeds","HomeGrownTobacco","Joint","Cigarette","QualityJoint","TradingItem","Book","PlushDog","DeadChildToy","Crayons","AmeliaHoodie","PocketTools","Shovel","LockPick","Crowbar","Hatchet","Helmet","Vest","Bag","SawBlade","Key_PharmacyDoor","Pickaxe","HeatLamp","Mixer","Termostat","BrokenToy","SleepingFloor","ShelterSleepingFloor"
};
static volatile LONG g_SelectedItem = -1;
static volatile LONG g_ItemQuantity = 1;
static uintptr_t g_ItemFilterAddr = 0;
static uint8_t g_ItemFilterOriginal[7]{};
static void* g_ItemFilterStub = nullptr;
static bool g_ItemFilterEnabled = false;

extern "C" __declspec(noinline) uint64_t __fastcall FilterItem(const char* candidate)
{
    const LONG selected = g_SelectedItem;
    if (selected < 0) return 1; // no filter: preserve the game's original quantity
    if (selected >= (LONG)_countof(g_ItemNames) || !candidate || strcmp(g_ItemNames[selected], candidate) != 0) return 0;
    LONG quantity = g_ItemQuantity; if (quantity < 1) quantity = 1;
    return (uint64_t)(uint32_t)quantity << 32 | 1;
}

static void* AllocateNear(uintptr_t address, size_t size)
{
    // A five-byte JMP needs the target within +/- 2 GB.  Probe addresses
    // around the game's module before falling back to failure.
    const uintptr_t step = 0x100000;
    for (uintptr_t offset = step; offset < 0x7FFF0000; offset += step) {
        for (int sign = -1; sign <= 1; sign += 2) {
            uintptr_t hint = sign < 0 ? address - offset : address + offset;
            void* block = VirtualAlloc((void*)hint, size, MEM_RESERVE | MEM_COMMIT, PAGE_EXECUTE_READWRITE);
            if (block) {
                const int64_t distance = (int64_t)(uintptr_t)block - (int64_t)(address + 5);
                if (distance >= INT32_MIN && distance <= INT32_MAX) return block;
                VirtualFree(block, 0, MEM_RELEASE);
            }
        }
    }
    return nullptr;
}

static bool ToggleItemFilter(bool enable)
{
    if (!enable) {
        if (g_ItemFilterAddr && g_ItemFilterEnabled) RestoreBytesSafe(g_ItemFilterAddr, g_ItemFilterOriginal, sizeof(g_ItemFilterOriginal));
        if (g_ItemFilterStub) { VirtualFree(g_ItemFilterStub, 0, MEM_RELEASE); g_ItemFilterStub = nullptr; }
        g_ItemFilterEnabled = false; return true;
    }
    HMODULE h = GetModuleHandleA("This War of Mine.exe"); if (!h) return false;
    if (!g_ItemFilterAddr) {
        const char sig[] = "\x44\x0F\x42\xC0\x48\x03\xD3";
        g_ItemFilterAddr = PatternScanModule(sig, "xxxxxxx", h);
        if (!g_ItemFilterAddr) return false;
        memcpy(g_ItemFilterOriginal, (void*)g_ItemFilterAddr, sizeof(g_ItemFilterOriginal));
    }
    if (!g_ItemFilterStub) {
        uint8_t* p = (uint8_t*)AllocateNear(g_ItemFilterAddr, 128); if (!p) return false;
        g_ItemFilterStub = p; size_t n = 0;
        memcpy(p + n, g_ItemFilterOriginal, 7); n += 7; // cmovb r8d,eax; add rdx,rbx
        const uint8_t save[] = { 0x50,0x53,0x51,0x52,0x41,0x50,0x41,0x51,0x48,0x83,0xEC,0x28,0x48,0x8B,0x0A };
        memcpy(p+n, save, sizeof(save)); n += sizeof(save); // rcx = item-name pointer
        p[n++]=0x48; p[n++]=0xB8; uintptr_t callback=(uintptr_t)&FilterItem; memcpy(p+n,&callback,8); n+=8; p[n++]=0xFF; p[n++]=0xD0;
        const uint8_t restore[] = { 0x49,0x89,0xC2,0x48,0x83,0xC4,0x28,0x41,0x59,0x41,0x58,0x5A,0x59,0x5B,0x58,0x45,0x84,0xD2 };
        memcpy(p+n, restore, sizeof(restore)); n += sizeof(restore); // r10 = result; restore registers
        p[n++]=0x0F; p[n++]=0x84; size_t rejectDisp=n; n+=4; // jz game+12
        const uint8_t getQty[] = { 0x49,0xC1,0xEA,0x20,0x45,0x85,0xD2 };
        memcpy(p+n,getQty,sizeof(getQty)); n+=sizeof(getQty);
        p[n++]=0x0F; p[n++]=0x84; size_t noQtyDisp=n; n+=4; // jz game+7
        const uint8_t setQty[] = { 0x45,0x89,0xD0 }; memcpy(p+n,setQty,sizeof(setQty)); n+=sizeof(setQty);
        size_t normal=n; p[n++]=0xE9; int32_t normalRel=(int32_t)((g_ItemFilterAddr+7)-((uintptr_t)p+n+4)); memcpy(p+n,&normalRel,4); n+=4;
        int32_t rejectRel=(int32_t)((g_ItemFilterAddr+12)-((uintptr_t)p+rejectDisp+4)); memcpy(p+rejectDisp,&rejectRel,4);
        int32_t noQtyRel=(int32_t)((uintptr_t)p+normal-((uintptr_t)p+noQtyDisp+4)); memcpy(p+noQtyDisp,&noQtyRel,4);
    }
    uint8_t detour[7] = { 0xE9,0,0,0,0,0x90,0x90 };
    int32_t rel=(int32_t)((uintptr_t)g_ItemFilterStub-(g_ItemFilterAddr+5)); memcpy(detour+1,&rel,4);
    WritePatchSafe_NoExpectedCheck(g_ItemFilterAddr, detour, sizeof(detour)); g_ItemFilterEnabled=true; return true;
}

static bool FindGodModeAddress()
{
    if (g_GodModeAddr) return true;
    HMODULE h = GetModuleHandleA("This War of Mine.exe");
    if (!h) {
        Log("FindGodModeAddress: module not present yet");
        return false;
    }
    uintptr_t found = PatternScanModule("\x0F\xB6\x81\xC6\x02\x00\x00", "xxxxxxx", h);
    if (!found) {
        Log("FindGodModeAddress: pattern not found");
        return false;
    }
    // sanity check
    if (!IsAddressInModule(found, h)) {
        Log("FindGodModeAddress: found address not inside module");
        return false;
    }
    // check region
    if (!IsRegionWritableExecutable(found, 7)) {
        Log("FindGodModeAddress: region not committed/executable at %p", (void*)found);
        // still accept but log; we'll try patch carefully
    }
    g_GodModeAddr = found;
    // backup original bytes (safe copy)
    memcpy(g_GodModeOrig, (void*)g_GodModeAddr, 7);
    Log("FindGodModeAddress: success @ %p", (void*)g_GodModeAddr);
    return true;
}

static void ToggleGodModeDeferred(bool enable)
{
    Log("ToggleGodModeDeferred called -> %d", (int)enable);
    if (!enable) {
        if (g_GodModeAddr && g_GodModeEnabled) {
            RestoreBytesSafe(g_GodModeAddr, g_GodModeOrig, 7);
            g_GodModeEnabled = false;
            Log("GodMode disabled (restored).");
        }
        return;
    }

    // enable path
    if (!FindGodModeAddress()) {
        MessageBoxA(NULL, "GodMode pattern not found. Cannot enable.", "Trainer", MB_ICONERROR);
        return;
    }

    // verify that current bytes are expected original BEFORE patching � if not, warn and abort
    uint8_t current[7];
    memcpy(current, (void*)g_GodModeAddr, 7);
    if (memcmp(current, g_GodModeOrig, 7) != 0) {
        // not equal to expected original: do not patch to avoid crash
        char buf[256];
        sprintf_s(buf, "GodMode: original bytes don't match expected (found != expected). Aborting patch.\naddress=%p", (void*)g_GodModeAddr);
        Log(buf);
        MessageBoxA(NULL, buf, "Trainer", MB_ICONERROR);
        return;
    }

    // apply
    WritePatchSafe_NoExpectedCheck(g_GodModeAddr, g_GodModePatch, 7);
    g_GodModeEnabled = true;
    Log("GodMode enabled.");
}

// ---------------- ImGui UI ----------------
static bool ui_god = false;
static bool ui_cheatKeys = false;
static bool ui_tactical = false;
static bool ui_backpack = false;
static bool ui_itemFilter = false;
static char ui_status[128] = "Ready - signatures target TWoM 6.0.0 GOG.";

static void SetUiStatus(const char* feature, bool ok)
{
    sprintf_s(ui_status, "%s: %s", feature, ok ? "enabled" : "signature not found (unsupported game build)");
    Log("%s", ui_status);
}

static void RenderMenu()
{
    if (!g_ShowMenu) return;
    ImGui::Begin("TWoM Trainer - Safe (x64)", &g_ShowMenu);

    if (ImGui::Checkbox("God Mode", &ui_god)) {
        ToggleGodModeDeferred(ui_god);
    }

    if (ImGui::Checkbox("Activate native cheat keys", &ui_cheatKeys)) {
        SetUiStatus("Native cheat keys", ToggleCheatKeys(ui_cheatKeys));
    }
    ImGui::TextDisabled("I = add items at base | Shift = toggle game speed");
    ImGui::BeginDisabled(!ui_cheatKeys);
    if (ImGui::Checkbox("Tactical Mode (Shift = slow)", &ui_tactical)) {
        SetUiStatus("Tactical mode", ToggleTacticalMode(ui_tactical));
    }
    ImGui::EndDisabled();
    if (ImGui::Checkbox("Increase Backpack (99 slots)", &ui_backpack)) {
        SetUiStatus("Backpack", ToggleBackpack(ui_backpack));
    }
    ImGui::Separator();
    if (ImGui::Checkbox("Add item filter", &ui_itemFilter)) {
        SetUiStatus("Item filter", ToggleItemFilter(ui_itemFilter));
    }
    ImGui::BeginDisabled(!ui_itemFilter);
    const char* itemPreview = g_SelectedItem < 0 ? "No filter (all items)" : g_ItemNames[g_SelectedItem];
    ImGui::SetNextItemWidth(250);
    if (ImGui::BeginCombo("Item", itemPreview)) {
        if (ImGui::Selectable("No filter (all items)", g_SelectedItem < 0)) g_SelectedItem = -1;
        for (int i = 0; i < (int)_countof(g_ItemNames); ++i) {
            if (ImGui::Selectable(g_ItemNames[i], g_SelectedItem == i)) g_SelectedItem = i;
        }
        ImGui::EndCombo();
    }
    int quantity = g_ItemQuantity;
    if (ImGui::InputInt("Amount", &quantity)) g_ItemQuantity = quantity < 1 ? 1 : quantity;
    ImGui::EndDisabled();
    ImGui::TextWrapped("%s", ui_status);

    ImGui::Text("INSERT to toggle menu");
    ImGui::End();
}

// ---------------- WndProc ----------------
LRESULT CALLBACK WndProc(HWND hWnd, UINT uMsg, WPARAM wParam, LPARAM lParam)
{
    if (g_ShowMenu && ImGui_ImplWin32_WndProcHandler(hWnd, uMsg, wParam, lParam))
        return TRUE;

    if (uMsg == WM_KEYUP && wParam == VK_INSERT) {
        g_ShowMenu = !g_ShowMenu;
        return 0;
    }

    return CallWindowProc(g_oWndProc, hWnd, uMsg, wParam, lParam);
}

// ---------------- EndScene hook ----------------
static HRESULT __stdcall hkEndScene(LPDIRECT3DDEVICE9 pDevice)
{
    if (!g_Initialized) {
        g_hWnd = FindWindowA(NULL, "This War of Mine");
        ImGui::CreateContext();
        ImGui_ImplWin32_Init(g_hWnd);
        ImGui_ImplDX9_Init(pDevice);

        // hook WndProc (if g_hWnd valid)
        if (g_hWnd) {
            g_oWndProc = (WNDPROC)SetWindowLongPtr(g_hWnd, GWLP_WNDPROC, (LONG_PTR)WndProc);
            Log("WndProc hooked: %p", (void*)g_oWndProc);
        }
        else {
            Log("hkEndScene: game window not found at init");
        }

        // do NOT scan/patch here automatically (deferred until toggle)
        g_Initialized = true;
        Log("hkEndScene initialized (deferred scans)");
    }

    // ImGui frame
    ImGui_ImplDX9_NewFrame();
    ImGui_ImplWin32_NewFrame();
    ImGui::NewFrame();

    RenderMenu();

    ImGui::EndFrame();
    ImGui::Render();
    ImGui_ImplDX9_RenderDrawData(ImGui::GetDrawData());

    return oEndScene(pDevice);
}

// Maximizing/resizing a D3D9 window normally calls Reset.  ImGui owns
// device-dependent resources, so they must be released before Reset and
// created again only after it succeeds.
static HRESULT __stdcall hkReset(LPDIRECT3DDEVICE9 pDevice, D3DPRESENT_PARAMETERS* pPresentationParameters)
{
    if (g_Initialized) ImGui_ImplDX9_InvalidateDeviceObjects();
    HRESULT result = oReset(pDevice, pPresentationParameters);
    if (SUCCEEDED(result) && g_Initialized) {
        ImGui_ImplDX9_CreateDeviceObjects();
        Log("DX9 device reset completed");
    }
    else if (FAILED(result)) {
        Log("DX9 device reset failed: 0x%08X", (unsigned int)result);
    }
    return result;
}

// ---------------- bootstrap (dummy device) ----------------
static DWORD WINAPI MainThread(LPVOID)
{
    Log("MainThread start");

    WNDCLASSEXA wc = { sizeof(WNDCLASSEXA), CS_CLASSDC, DefWindowProcA, 0L,0L,
                       GetModuleHandleA(NULL), NULL, NULL, NULL, NULL,
                       "DummyWindowTrainer", NULL };
    RegisterClassExA(&wc);
    HWND hWnd = CreateWindowA("DummyWindowTrainer", "Dummy", WS_OVERLAPPEDWINDOW,
        0, 0, 100, 100, NULL, NULL, wc.hInstance, NULL);

    LPDIRECT3D9 pD3D = Direct3DCreate9(D3D_SDK_VERSION);
    if (!pD3D) {
        Log("Direct3DCreate9 failed");
        return 1;
    }

    D3DPRESENT_PARAMETERS d3dpp{};
    d3dpp.Windowed = TRUE;
    d3dpp.SwapEffect = D3DSWAPEFFECT_DISCARD;
    d3dpp.hDeviceWindow = hWnd;

    LPDIRECT3DDEVICE9 pDummyDevice = nullptr;
    if (FAILED(pD3D->CreateDevice(D3DADAPTER_DEFAULT, D3DDEVTYPE_HAL,
        hWnd, D3DCREATE_SOFTWARE_VERTEXPROCESSING, &d3dpp, &pDummyDevice))) {
        Log("CreateDevice failed for dummy");
        pD3D->Release();
        DestroyWindow(hWnd);
        UnregisterClassA("DummyWindowTrainer", wc.hInstance);
        return 1;
    }

    void** vtable = *reinterpret_cast<void***>(pDummyDevice);
    oEndScene = (tEndScene)vtable[42];
    oReset = (tReset)vtable[16];

    pDummyDevice->Release();
    pD3D->Release();
    DestroyWindow(hWnd);
    UnregisterClassA("DummyWindowTrainer", wc.hInstance);

    if (MH_Initialize() != MH_OK) {
        Log("MinHook Init failed");
        return 1;
    }
    if (MH_CreateHook((LPVOID)oEndScene, hkEndScene, reinterpret_cast<LPVOID*>(&oEndScene)) != MH_OK) {
        Log("MH_CreateHook failed");
        return 1;
    }
    if (MH_CreateHook((LPVOID)oReset, hkReset, reinterpret_cast<LPVOID*>(&oReset)) != MH_OK) {
        Log("MH_CreateHook Reset failed");
        return 1;
    }
    if (MH_EnableHook(MH_ALL_HOOKS) != MH_OK) {
        Log("MH_EnableHook failed");
        return 1;
    }

    Log("Hook enabled");
    return 0;
}

// ---------------- DllMain ----------------
BOOL APIENTRY DllMain(HMODULE hModule, DWORD ul_reason_for_call, LPVOID)
{
    if (ul_reason_for_call == DLL_PROCESS_ATTACH) {
        CreateThread(nullptr, 0, MainThread, nullptr, 0, nullptr);
    }
    else if (ul_reason_for_call == DLL_PROCESS_DETACH) {
        // restore if needed
        if (g_GodModeAddr && g_GodModeEnabled) RestoreBytesSafe(g_GodModeAddr, g_GodModeOrig, 7);
        ToggleCheatKeys(false);
        ToggleTacticalMode(false);
        ToggleBackpack(false);
        ToggleItemFilter(false);
        MH_DisableHook(MH_ALL_HOOKS);
        MH_Uninitialize();
        if (g_oWndProc && g_hWnd) SetWindowLongPtr(g_hWnd, GWLP_WNDPROC, (LONG_PTR)g_oWndProc);
        if (g_log) { fclose(g_log); g_log = nullptr; }
    }
    return TRUE;
}

