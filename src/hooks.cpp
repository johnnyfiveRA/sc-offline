#include "hooks.h"
#ifndef SCO_ASOP_HOST_COMPOSITION
#include "fleet.h"
#endif
#include "patches.h"
#include "teleport.h"
#include "sco/hook.h"
#include "sco/signatures.h"
#include "sco/game/asop.h"
#include "sco/game/offline.h"
#include <initializer_list>
#include <intrin.h>
#include <nmmintrin.h>
#include <share.h>

// fleet.cpp (5.0 offline list injection)
void FleetInjectOfflineList(uintptr_t provider);
uintptr_t Fleet_LastProvider();

bool            g_hooksInstalled = false;

// Every detour goes through sco-core's one patcher (sco/hook.h): caves near the target, the relay
// and trampoline, and a registry that refuses a second detour on one function.
static bool Detour(uint8_t* target, size_t stolen, void* detour, void** original, DWORD& err) {
    const sco::hook::Error e = sco::hook::InstallDetour(target, stolen, detour, original);
    if (e == sco::hook::Error::None) return true;
    err = e == sco::hook::Error::Protect ? sco::hook::LastOsError() : 0;
    Log("[!] detour at 0x%p: %s", static_cast<void*>(target), sco::hook::ErrorName(e));
    return false;
}

using ValidateFilterFn     = uint64_t(__fastcall*)(uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);
using ValidateProjectionFn = uint64_t(__fastcall*)(uintptr_t, uintptr_t, uintptr_t, uintptr_t);
static ValidateFilterFn     g_origValidateFilter     = nullptr;
static ValidateProjectionFn g_origValidateProjection = nullptr;

static const char* ArenaString(uintptr_t tagged) {
    const uintptr_t s = tagged & ~uintptr_t(3);
    if (!s) return "";
    return *reinterpret_cast<const size_t*>(s + 24) > 15 ? *reinterpret_cast<const char* const*>(s)
                                                          : reinterpret_cast<const char*>(s);
}

static void DescribeFilter(uintptr_t filter, char* out, size_t n) {
    __try {
        const int type = *reinterpret_cast<const int*>(filter + 28);
        const uintptr_t payload = *reinterpret_cast<const uintptr_t*>(filter + 16);
        if (type == 3 && payload) {
            const int count = Rd<int>(payload + 24);
            const uintptr_t rep = Rd<uintptr_t>(payload + 32);
            char kinds[64] = "";
            size_t k = 0;
            for (int i = 0; i < count && i < 8 && rep; ++i)
                k += snprintf(kinds + k, sizeof(kinds) - k, "%s%d", i ? "," : "", Rd<int>(Rd<uintptr_t>(rep + 8 + 8 * i) + 28));
            snprintf(out, n, "type=3 property='%.80s' op=%d values=%d kinds=[%s]",
                     ArenaString(Rd<uintptr_t>(payload + 40)), Rd<int>(payload + 48), count, kinds);
        }
        else if (type == 5 && payload)
            snprintf(out, n, "type=5 property='%.80s' bit=%d", ArenaString(*reinterpret_cast<const uintptr_t*>(payload + 16)),
                     *reinterpret_cast<const int*>(payload + 24));
        else if (type == 2 && payload)
            snprintf(out, n, "type=2 value='%.80s' kind=%d", ArenaString(*reinterpret_cast<const uintptr_t*>(payload + 16)),
                     *reinterpret_cast<const int*>(payload + 36));
        else
            snprintf(out, n, "type=%d payload=0x%llx", type, static_cast<unsigned long long>(payload));
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        snprintf(out, n, "<unreadable filter 0x%llx>", static_cast<unsigned long long>(filter));
    }
}

static void DescribeDescriptor(uintptr_t d, char* out, size_t n) {
    size_t k = 0;
    out[0] = '\0';
    for (uintptr_t off = 0; off < 0xE0 && k + 40 < n; off += 8) {
        __try {
            const uintptr_t p = Rd<uintptr_t>(d + off);
            const char* s = nullptr;
            if (p > 0x10000 && p < 0x7FFFFFFFFFFF) {
                const char* c = reinterpret_cast<const char*>(p);
                int len = 0;
                while (len < 64 && c[len] >= 0x20 && c[len] < 0x7F) ++len;
                if (len >= 3 && c[len] == '\0') s = c;
            }
            if (s) k += snprintf(out + k, n - k, " +%llx='%.48s'", static_cast<unsigned long long>(off), s);
        } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
}

static void DumpPropertyRegistry(uintptr_t self) {
    static volatile LONG done = 0;
    if (InterlockedExchange(&done, 1)) return;
    __try {
        for (int t = 0; t < 8; ++t)
            Log("[inv] registry: property type %d allowed-op mask 0x%08x", t, Rd<uint32_t>(self + 4 * (638 + 3 * t)));
        const uintptr_t head = Rd<uintptr_t>(self + 0x440);
        int count = 0;
        for (uintptr_t node = Rd<uintptr_t>(head); node && node != head && count < 2000; node = Rd<uintptr_t>(node), ++count) {
            const uintptr_t d = Rd<uintptr_t>(node + 24);
            char names[512];
            DescribeDescriptor(d, names, sizeof(names));
            Log("[inv] registry: key=0x%08x type=%d desc=0x%llx%s", Rd<uint32_t>(node + 16), d ? Rd<int>(d + 20) : -1,
                static_cast<unsigned long long>(d), names);
        }
        Log("[inv] registry: %d properties", count);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        Log("[inv] registry: dump faulted");
    }
}

static uint32_t Crc32c(const char* s) {
    uint32_t c = 0xFFFFFFFFu;
    for (; *s; ++s) c = _mm_crc32_u8(c, static_cast<uint8_t>(*s));
    return ~c;
}

static bool PropertyRegistered(uintptr_t self, uint32_t key) {
    const uintptr_t head = Rd<uintptr_t>(self + 0x440);
    int guard = 0;
    for (uintptr_t node = Rd<uintptr_t>(head); node && node != head && guard < 4000; node = Rd<uintptr_t>(node), ++guard)
        if (Rd<uint32_t>(node + 16) == key) return true;
    return false;
}

static const char* UnregisteredFilterProperty(uintptr_t self, uintptr_t filter) {
    __try {
        const int type = Rd<int>(filter + 28);
        const uintptr_t payload = Rd<uintptr_t>(filter + 16);
        if (!payload || (type != 3 && type != 5)) return nullptr;
        const char* name = ArenaString(Rd<uintptr_t>(payload + (type == 3 ? 40 : 16)));
        if (!name[0] || PropertyRegistered(self, Crc32c(name))) return nullptr;
        return name;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return nullptr;
    }
}

static uint64_t __fastcall Hook_ValidateFilter(uintptr_t self, uintptr_t parent, uintptr_t state, uintptr_t filter,
                                               uintptr_t a5, uintptr_t a6, uintptr_t a7, uintptr_t a8) {
    const uint64_t r = g_origValidateFilter(self, parent, state, filter, a5, a6, a7, a8);
    if (r == 1 && parent != 0) {
        if (const char* prop = UnregisteredFilterProperty(self, filter)) {
            static volatile LONG reported = 0;
            if (InterlockedIncrement(&reported) <= 20)
                Log("[inv] dropping filter on property '%.80s' (not indexed offline)", prop);
            return 4;
        }
    }
    if (r == 1 || r == 3) {
        DumpPropertyRegistry(self);
        char desc[256];
        DescribeFilter(filter, desc, sizeof(desc));
        Log("[inv] filter REJECTED (result %llu, parent 0x%llx): %s", static_cast<unsigned long long>(r),
            static_cast<unsigned long long>(parent), desc);
    }
    return r;
}

static uint64_t __fastcall Hook_ValidateProjection(uintptr_t self, uintptr_t state, uintptr_t projection, uintptr_t a4) {
    const uint64_t r = g_origValidateProjection(self, state, projection, a4);
    if (r != 0) Log("[inv] projection REJECTED (result %llu, projection 0x%llx)", static_cast<unsigned long long>(r),
                    static_cast<unsigned long long>(projection));
    return r;
}

#ifndef SCO_ASOP_HOST_COMPOSITION
using InstanceGroupQueryFn = void(__fastcall*)(uintptr_t, uintptr_t, uintptr_t*);
static InstanceGroupQueryFn g_origInstanceGroupQuery = nullptr;
static uintptr_t*           g_servicesManager = nullptr;

// elevator.instance_group_query checks the services manager load (+0x5B) and its hub call (+0x99).
static bool PrepareInstanceGroupQuery(uint8_t*) {
    g_servicesManager = reinterpret_cast<uintptr_t*>(sco::Sig("elevator.services_manager"));
    return true;
}

static void __fastcall Hook_InstanceGroupQuery(uintptr_t self, uintptr_t key, uintptr_t* out) {
    uintptr_t hub = 0;
    __try {
        const uintptr_t mgr = *g_servicesManager;
        if (mgr) hub = reinterpret_cast<uintptr_t(__fastcall*)(uintptr_t)>(Rd<uintptr_t>(Rd<uintptr_t>(mgr) + sco::game::offline::kServicesHubSlot))(mgr);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        hub = 0;
    }
    if (hub) { g_origInstanceGroupQuery(self, key, out); return; }
    out[1] = out[0];
    static volatile LONG reported = 0;
    if (InterlockedIncrement(&reported) <= 5)
        Log("[fix] hangar instance-group lookup skipped: server services hub unavailable offline (prevented crash)");
}

using EntitlementsResultFn = void(__fastcall*)(uintptr_t, uintptr_t);
using RetrieveVehicleFn    = void(__fastcall*)(uintptr_t, uintptr_t);
using EntitlementsArrayFn  = uintptr_t(__fastcall*)(uintptr_t);
static EntitlementsResultFn g_origEntitlementsResult = nullptr;
static RetrieveVehicleFn    g_origRetrieveVehicle = nullptr;
static EntitlementsArrayFn  g_origEntitlementsArray = nullptr;
static void __fastcall Hook_EntitlementsResult(uintptr_t self, uintptr_t result);
static void __fastcall Hook_RetrieveVehicle(uintptr_t asop, uintptr_t slot);
static uintptr_t __fastcall Hook_EntitlementsArray(uintptr_t result);
static bool PrepareRetrieveVehicle(uint8_t* target);

#else
using StrCtorFn = void*(__fastcall*)(void*, const char*);
using StrDtorFn = void(__fastcall*)(void*);
static StrCtorFn g_strCtor = nullptr;
static StrDtorFn g_strDtor = nullptr;
bool MakeCryString(void* out, const char* text) {
    if (!g_strCtor) return false;
    g_strCtor(out, text); return true;
}
void FreeCryString(void* value) { if (g_strDtor) g_strDtor(value); }
#endif

// Each target is a sco-core signature row (sco/game/offline.h; the retrieve hook's is the ASOP row
// asop.fleet_retrieve); a hook is installed only when its capability is ready.
struct HookSpec {
    const char*   name;
    const char*   row;
    const char*   cap;
    size_t      stolen;
    void*       detour;
    void**      original;
    bool      (*prepare)(uint8_t* target);
};

static const HookSpec kHooks[] = {
    { "inventory filter validator", "inventory.validate_filter", "inventory.filter_validator",
      5, reinterpret_cast<void*>(&Hook_ValidateFilter), reinterpret_cast<void**>(&g_origValidateFilter), nullptr },
    { "inventory projection validator", "inventory.validate_projection", "inventory.projection_validator",
      5, reinterpret_cast<void*>(&Hook_ValidateProjection), reinterpret_cast<void**>(&g_origValidateProjection), nullptr },
#ifndef SCO_ASOP_HOST_COMPOSITION
    { "hangar elevator crash guard", "elevator.instance_group_query", "elevator.crash_guard",
      5, reinterpret_cast<void*>(&Hook_InstanceGroupQuery), reinterpret_cast<void**>(&g_origInstanceGroupQuery),
      &PrepareInstanceGroupQuery },
    { "fleet manager ship list (offline)", "fleet.entitlements_result", "fleet.ship_list",
      5, reinterpret_cast<void*>(&Hook_EntitlementsResult), reinterpret_cast<void**>(&g_origEntitlementsResult),
      nullptr },
    { "fleet terminal list (offline, 5.0)", "fleet.entitlements_array", "fleet.ship_list",
      6, reinterpret_cast<void*>(&Hook_EntitlementsArray), reinterpret_cast<void**>(&g_origEntitlementsArray),
      nullptr },
    { "fleet manager retrieve -> spaceport ATC", "asop.fleet_retrieve", "fleet.retrieve_atc",
      5, reinterpret_cast<void*>(&Hook_RetrieveVehicle), reinterpret_cast<void**>(&g_origRetrieveVehicle),
      &PrepareRetrieveVehicle },
#endif
};
static PatchStatus g_hookStatus[sizeof(kHooks) / sizeof(kHooks[0])];

void InstallHooks() {
#ifdef SCO_ASOP_HOST_COMPOSITION
    // Retained legacy contracts/missions use string constructors, NOT fleet hooks.
    g_strCtor = reinterpret_cast<StrCtorFn>(sco::Sig("fleet.string_ctor"));
    g_strDtor = reinterpret_cast<StrDtorFn>(sco::Sig("fleet.string_dtor"));
#endif
    for (size_t i = 0; i < sizeof(kHooks) / sizeof(kHooks[0]); ++i) {
        const HookSpec& h = kHooks[i];
        PatchStatus& st = g_hookStatus[i];
        st.expected = 1;
        if (!OfflineCapReady(h.cap)) { st.result = PatchResult::NotFound; continue; }
        uint8_t* target = sco::Sig(h.row);
        st.sites = 1;
        if (h.prepare && !h.prepare(target)) { st.result = PatchResult::NotFound; continue; }
        if (!Detour(target, h.stolen, h.detour, h.original, st.err)) { st.result = PatchResult::ProtectFailed; continue; }
        st.result = PatchResult::Applied;
        st.at = target;
        g_hooksInstalled = true;
    }
}

void LogHooks() {
    for (size_t i = 0; i < sizeof(kHooks) / sizeof(kHooks[0]); ++i)
        LogOfflinePatch(kHooks[i].name, g_hookStatus[i], kHooks[i].cap);
}

bool HookFunction(uint8_t* target, size_t stolen, void* detour, void** original) {
    DWORD err = 0;
    if (!target || !Detour(target, stolen, detour, original, err)) return false;
    g_hooksInstalled = true;
    return true;
}

// Memory near .text (within rel32 reach of the code that points at it), from sco-core's caves.
uint8_t* NearData(size_t n) {
    return g_text.base ? sco::hook::AllocateNear(g_text.base, n) : nullptr;
}

#ifndef SCO_ASOP_HOST_COMPOSITION
constexpr size_t   kEntitlementSize = 0x150;
// The fleet ships' entitlement URN: urn:sc:platform:entitlement:uuid:<id>. CSCURN bytes +0x00
// namespace (6 platform; 0x11 = none), +0x01 type (0x16 entitlement; 0x1E = none), +0x08 kind
// (3 uuid; 5 = none), +0x20 the id's variant (2 = a 16-byte id at +0x10). The game reads a URN with
// any "none" byte as unset (0x441F50 on 4.10.196), and the terminal then offers no Deliver, Retrieve
// or Claim on the row; 0x1E11 / kind 5, used before, is exactly the list builder's unset URN.
constexpr uint16_t kUrnType = 0x1606;
constexpr uint8_t  kUrnKindUuid = 3;
constexpr uint8_t  kUrnIdGuid = 2;
constexpr uint64_t kShipUrnMarker = 0x53434F4600000000ull;
constexpr size_t   kSlotUrn = 0x1698;
constexpr size_t   kAsopAtcId = sco::game::asop::kKioskAtc;   // 0x9F8, pinned by asop.fleet_retrieve +0xC7

struct FleetShip { char name[64]; uint64_t guid[2]; };
// Same bound as the spawn menu (spawner.cpp kMaxMenuShips): ships.txt holds 1102 entries, and the
// old 1024 here dropped the last 78 from the fleet manager without saying so.
constexpr int kMaxFleetShips = 2048;

static FleetShip* g_ships = nullptr;
static int        g_shipCount = 0;
static uint8_t*   g_fakeEntitlements = nullptr;

uint8_t* FleetEntRec(int i) {   // parallel to g_ships[i]; null when the pool is absent
    return g_fakeEntitlements ? g_fakeEntitlements + (size_t)i * kEntitlementSize : nullptr;
}
static SRWLOCK    g_shipsLock = SRWLOCK_INIT;
static bool       g_shipsBuilt = false;

// History slots never move or get reused. Fleet records retain these IDs, not row positions.
constexpr int kMaxFleetHistory = 8192;
static FleetShip g_shipHistory[kMaxFleetHistory];
static int g_shipHistoryCount = 0;
static bool g_shipIssued[kMaxFleetHistory] = {};

static int RememberFleetShip(const FleetShip& ship) {
    for (int id = 0; id < g_shipHistoryCount; ++id)
        if (_stricmp(g_shipHistory[id].name, ship.name) == 0) return id;
    if (g_shipHistoryCount == kMaxFleetHistory) return -1;
    const int id = g_shipHistoryCount++;
    g_shipHistory[id] = ship;
    return id;
}

// Called with g_shipsLock held. Historical names remain valid even when not issued.
static int IssuedFleetShip(uint64_t q) {
    if ((q & 0xFFFFFFFF00000000ull) != kShipUrnMarker) return -1;
    const uint32_t id = static_cast<uint32_t>(q);
    return id < static_cast<uint32_t>(g_shipHistoryCount) && g_shipIssued[id]
        ? static_cast<int>(id) : -1;
}

using StrCtorFn          = void*(__fastcall*)(void* out, const char* s);
using StrDtorFn          = void(__fastcall*)(void* s);
using GetATCCompFn       = uint64_t*(__fastcall*)(uint64_t* out, uint64_t entityId);
using RequestTakingOffFn = void(__fastcall*)(uintptr_t atc, uint64_t player, void* location, uint64_t vehicle,
                                             bool spawnVehicle, void* archetype, void* padFilter);
static StrCtorFn          g_strCtor = nullptr;

bool MakeCryString(void* out, const char* s) {
    if (!g_strCtor) return false;
    g_strCtor(out, s);
    return true;
}
static StrDtorFn          g_strDtor = nullptr;

void FreeCryString(void* s) {
    if (g_strDtor) g_strDtor(s);
}
static GetATCCompFn       g_getATCComp = nullptr;
static RequestTakingOffFn g_requestTakingOff = nullptr;

// fleet.retrieve_atc: asop.fleet_retrieve checks the kiosk ATC id load (+0xC7) and the
// GetATCComponent call (+0xDD, atc.get_component); fleet.takeoff_command the g_ATC_requestTakeOff
// command whose calls give the CryString ctor / dtor and RequestTakingOff.
static bool PrepareRetrieveVehicle(uint8_t*) {
    g_getATCComp       = reinterpret_cast<GetATCCompFn>(sco::Sig("atc.get_component"));
    g_strCtor          = reinterpret_cast<StrCtorFn>(sco::Sig("fleet.string_ctor"));
    g_strDtor          = reinterpret_cast<StrDtorFn>(sco::Sig("fleet.string_dtor"));
    g_requestTakingOff = reinterpret_cast<RequestTakingOffFn>(sco::Sig("fleet.request_taking_off"));
    return true;
}

// PTU 5.0: ClientPlayerInfo +0x8 is a CEntityHandle, not a 64-bit EntityId (see sco-core reads.cpp).
// RequestShipFromAtc hands this value to RequestTakingOff, which expects the player's GEID (4.x
// semantics), so read the id through the player entity's CEntity::GetId (vtable +0x08) instead.
static uint64_t LocalPlayerId() {
    uintptr_t actor = 0, entity = 0;
    if (!GetLocalPlayer(actor, entity)) return 0;
    __try {
        uint64_t eid = 0;
        const uint64_t* p = VCall<const uint64_t*>(entity, 0x08, &eid);
        return p ? *p : 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return 0;
    }
}

static void FindClassGuids(uintptr_t registry, const uintptr_t* classes) {
    // 5.0.204: GUID std::map _Myhead at registry+0x58; 5.0.205: lock shrank by 0x10 -> registry+0x48.
    // Read the exact displacement from CEntityClassRegistry::FindClassByGUID (vt[3]): mov r10, [rsi+disp8].
    size_t guidMapOff = 0x48;
    const uintptr_t vt = Rd<uintptr_t>(registry);
    const auto* fn = reinterpret_cast<const uint8_t*>(Rd<uintptr_t>(vt + 0x18));
    if (fn) {
        for (size_t i = 0; i < 0xA0; ++i) {
            if (fn[i] == 0x4C && fn[i + 1] == 0x8B && fn[i + 2] == 0x56 &&
                fn[i + 4] == 0x49 && fn[i + 5] == 0x8B && fn[i + 6] == 0xD2 &&
                fn[i + 7] == 0x49 && fn[i + 8] == 0x8B && fn[i + 9] == 0x4A && fn[i + 10] == 0x08) {
                guidMapOff = fn[i + 3];
                break;
            }
        }
    }
    const uintptr_t head = Rd<uintptr_t>(registry + guidMapOff);
    uintptr_t stack[256];
    int sp = 0;
    const uintptr_t root = Rd<uintptr_t>(head + 0x08);
    if (root && !Rd<uint8_t>(root + 0x19)) stack[sp++] = root;
    while (sp) {
        const uintptr_t n = stack[--sp];
        const uintptr_t cls = Rd<uintptr_t>(n + 0x30);
        for (int i = 0; i < g_shipCount; ++i)
            if (classes[i] == cls) { g_ships[i].guid[0] = Rd<uint64_t>(n + 0x20); g_ships[i].guid[1] = Rd<uint64_t>(n + 0x28); }
        for (size_t off : { size_t(0x00), size_t(0x10) }) {
            const uintptr_t c = Rd<uintptr_t>(n + off);
            if (c && !Rd<uint8_t>(c + 0x19) && sp < 256) stack[sp++] = c;
        }
    }
}

static int BuildFleetShips() {
    char path[MAX_PATH];
    if (!ShipsFilePath(path, sizeof(path)) || !g_tp.entitySystem || !*g_tp.entitySystem) return 0;
    FILE* f = _fsopen(path, "r", _SH_DENYNO);
    if (!f) { Log("[fleet] can't open %s", path); return 0; }
    static FleetShip ships[kMaxFleetShips];
    static uintptr_t classes[kMaxFleetShips];
    g_ships = ships;
    int missing = 0;
    char line[128];
    const uintptr_t registry = VCall<uintptr_t>(*g_tp.entitySystem, 0xC0);
    while (fgets(line, sizeof(line), f)) {
        line[strcspn(line, "\r\n#")] = 0;
        char* name = line + strspn(line, " \t");
        if (!*name) continue;
        if (g_shipCount >= kMaxFleetShips) { Log("[fleet] more than %d ships in %s; the rest are left out", kMaxFleetShips, path); break; }
        const uintptr_t cls = VCall<uintptr_t>(registry, 0x20, static_cast<const char*>(name));
        if (!cls) { if (++missing <= 5) Log("[fleet] unknown ship class '%s' (skipped)", name); continue; }
        strncpy_s(ships[g_shipCount].name, name, _TRUNCATE);
        classes[g_shipCount++] = cls;
    }
    fclose(f);
    FindClassGuids(registry, classes);

    int kept = 0;
    int ids[kMaxFleetShips];
    memset(g_shipIssued, 0, sizeof(g_shipIssued));
    for (int i = 0; i < g_shipCount; ++i) {
        uint64_t guid[2] = { ships[i].guid[0], ships[i].guid[1] };
        if (!(guid[0] | guid[1]) || VCall<uintptr_t>(registry, 0x18, guid) != classes[i]) {
            Log("[fleet] no class GUID for '%s' (skipped)", ships[i].name);
            continue;
        }
        const int id = RememberFleetShip(ships[i]);
        if (id < 0) { Log("[fleet] session ship history full; '%s' skipped", ships[i].name); continue; }
        ids[kept] = id;
        ships[kept++] = ships[i];
    }
    g_shipCount = kept;

    g_fakeEntitlements = static_cast<uint8_t*>(calloc(kept ? kept : 1, kEntitlementSize));
    for (int i = 0; g_fakeEntitlements && i < kept; ++i) {
        uint8_t* e = g_fakeEntitlements + i * kEntitlementSize;
        *reinterpret_cast<uint16_t*>(e + 0x00) = kUrnType;
        e[0x08] = kUrnKindUuid;
        *reinterpret_cast<uint64_t*>(e + 0x10) = kShipUrnMarker | static_cast<uint32_t>(ids[i]);
        g_shipIssued[ids[i]] = true;
        e[0x20] = kUrnIdGuid;
        e[0x50] = 3;
        *reinterpret_cast<uint32_t*>(e + 0x54) = 1;
        memcpy(e + 0x58, ships[i].guid, 16);
    }
    if (!g_fakeEntitlements) g_shipCount = 0;
    Log("[fleet] %d ships available in the fleet manager (%d unknown names)", g_shipCount, missing);
    return g_shipCount;
}

static int EnsureFleetShips() {
    AcquireSRWLockExclusive(&g_shipsLock);
    if (!g_shipsBuilt) {
        g_shipsBuilt = true;
        __try { BuildFleetShips(); } __except (EXCEPTION_EXECUTE_HANDLER) { g_shipCount = 0; Log("[fleet] fault while building the ship list"); }
    }
    const int n = g_shipCount;
    ReleaseSRWLockExclusive(&g_shipsLock);
    return n;
}

static void __fastcall Hook_EntitlementsResult(uintptr_t self, uintptr_t result) {
    bool failed = false;
    // 5.0 reads the query status as a dword at result+0x20 (0 = success); the success byte at +0
    // was the pre-5.0 layout.
    __try { failed = Rd<uint32_t>(result + 0x20) != 0; } __except (EXCEPTION_EXECUTE_HANDLER) {}
    // RE diagnostics for the 5.0 list-injection work (HANDOFF-version-5-updates.md): the self+0x10
    // query object and its vtable identify the class the handler pulls ship data from.
    static volatile LONG diag = 0;
    if (InterlockedIncrement(&diag) <= 3) {
        __try {
            const uintptr_t q = Rd<uintptr_t>(self + 0x10);
            Log("[fleet-diag] ent self=%llX result=%llX status=%u q10=%llX vt10=%llX",
                static_cast<unsigned long long>(self), static_cast<unsigned long long>(result),
                static_cast<unsigned>(Rd<uint32_t>(result + 0x20)), static_cast<unsigned long long>(q),
                static_cast<unsigned long long>(q ? Rd<uintptr_t>(q) : 0));
        } __except (EXCEPTION_EXECUTE_HANDLER) {}
    }
    if (failed && Fleet_UseGameList()) {
        static volatile LONG told = 0;
        if (!InterlockedExchange(&told, 1))
            Log("[fleet] asop_fleet_list = game: the game's own ship list, not ships.txt (its entitlement query failed, so it lists nothing; asop_fleet_list = ships lists ships.txt)");
        g_origEntitlementsResult(self, result);
        return;
    }
    const int n = failed ? EnsureFleetShips() : 0;
    if (!n) { g_origEntitlementsResult(self, result); return; }
    // The 5.0 success path reads nothing else from result (the old begin/end/cap fields are no
    // longer consulted), so a zeroed buffer with status 0 at +0x20 is a valid fake success.
    struct { uint8_t pad[0x20]; uint32_t status; uint8_t rest[0x20]; } fake = {};
    fake.status = 0;
    static volatile LONG reported = 0;
    if (InterlockedIncrement(&reported) <= 3) Log("[fleet] online ship list unavailable -> listing %d offline ships", n);
    g_origEntitlementsResult(self, reinterpret_cast<uintptr_t>(&fake));
    // 5.0: the terminal builder never runs offline, so the list stays empty; re-inject our own
    // entries through the game's SetDataList now that the failed query has settled (game thread).
    FleetInjectOfflineList(Fleet_LastProvider());
}

// ---- 5.0 UI-entry fabrication (used by fleet.cpp's FleetInjectOfflineList) ----------------------
// The provider list entries are kVehicleDataSize (0x140) bytes; the 5.0 builder's ingest writes
// the ship's CryString name handle at +0x00, the class GUID at +0x08, and the URN at
// +0xB8 (kVehicleUrn) -- the same offsets the 4.10-era reader in fleet.cpp already parses. The
// record fields at rec+0x50/+0x54 land at entry+0xB4/+0xB0; the ships.txt pool carries 3/1 there.
constexpr size_t kUiEntrySize = 0x140;

int FleetOfflineShipCount() { return EnsureFleetShips(); }

using StringInitFn = void(__fastcall*)(void*);
static StringInitFn g_strInit = nullptr;

bool FleetFillUiEntries(uint8_t* out, int n) {
    AcquireSRWLockShared(&g_shipsLock);
    // 5.0: entry+0x00 holds a CryString handle built by the game's own ctor (fleet.string_ctor).
    // The old "default name from rdata" shortcut was stale (the qword at base+0x8AEFB78 is 0x1
    // in 5.0.204.47090), which silently killed every injection; per-entry real names instead.
    // g_fakeEntitlements[i] is parallel to g_ships[i] (BuildFleetShips keeps them in lockstep).
    // Playtests 3/4: a ZERO CryString handle crashes the terminal's string getter (0x4677A4
    // reads [handle-8]). The entry-copy path (0x6012e00 -> 0x46b2b0 thunk -> getter) clones
    // the string at entry+0x110 for EVERY entry -- a zeroed +0x110 was the crash, not the
    // name at +0x00. Handles are validated; contracts.string_init makes a valid empty one.
    if (!g_strCtor) {
        g_strCtor = reinterpret_cast<StrCtorFn>(sco::Sig("fleet.string_ctor"));
        static volatile LONG ctord = 0;
        if (InterlockedIncrement(&ctord) <= 3)
            Log("[fleet] UI-entry string ctor: %s", g_strCtor ? "ok" : "MISSING");
    }
    if (!g_strInit) g_strInit = reinterpret_cast<StringInitFn>(sco::Sig("contracts.string_init"));
    bool ok = true;
    for (int i = 0; i < n && g_fakeEntitlements; ++i) {
        const uint8_t* e = g_fakeEntitlements + static_cast<size_t>(i) * kEntitlementSize;
        uint8_t* u = out + static_cast<size_t>(i) * kUiEntrySize;
        memset(u, 0, kUiEntrySize);
        uint64_t namePtr = 0;
        if (g_strCtor) g_strCtor(&namePtr, (g_ships && i < g_shipCount) ? g_ships[i].name : "");
        if (!namePtr && g_strInit) g_strInit(&namePtr);
        if (!namePtr) ok = false;
        memcpy(u + 0x00, &namePtr, sizeof(namePtr));          // per-entry CryString name handle
        // +0x110: CryStringT<wchar_t> location/status string (copied via UTF-16 copy ctor
        // 0x39C960, which copies len*2 bytes). Passing an ASCII CryStringT<char> from g_strCtor
        // overread the heap by 2x and rendered ASCII pairs as UTF-16 tofu boxes. Use the empty
        // CryString sentinel (len=0, alloc=0) so the UI falls through cleanly to "--" (or real
        // station name when stored) and both copy (len==0) and dtor (alloc<=0) are safe no-ops.
        uint64_t str110 = 0;
        if (g_strInit) g_strInit(&str110);
        if (!str110) ok = false;
        memcpy(u + 0x110, &str110, sizeof(str110));           // empty UTF-16 location/status handle (+0x110)
        // +0x118: copied raw by the entry-copy fn (0x6012f1e), never cloned, no dtor. The zero
        // qword is the prime tofu suspect for the terminal's LOCATION column (playtest 5);
        // a valid EMPTY string handle should render blank instead. Experiment: if the tofu
        // persists, the binding is elsewhere (+0xF8 entity id / +0x100 / +0x108 / widget-side).
        uint64_t h118 = 0;
        if (g_strInit) g_strInit(&h118);
        if (!h118) ok = false;
        memcpy(u + 0x118, &h118, sizeof(h118));
        memcpy(u + 0x08, e + 0x58, 16);                       // class GUID
        memcpy(u + 0xB0, e + 0x54, 4);                        // rec+0x54 (1 in the pool)
        u[0xB4] = e[0x50];                                    // rec+0x50 (3 in the pool)
        memcpy(u + 0xB8, e + 0x00, 2);                        // URN type
        u[0xC0] = e[0x08];                                    // URN kind
        memcpy(u + 0xC8, e + 0x10, 8);                        // URN id (marker|shipId)
        u[0xD8] = e[0x20];                                    // URN guid-kind
    }
    ReleaseSRWLockShared(&g_shipsLock);
    return ok;
}

// 5.0 terminal list: the ASOP builder ingests entitlement records through the result accessor
// (fleet.entitlements_array): rax = result+8 = {begin,end}, 0x150-stride records. Offline the
// array is empty and the terminal lists nothing; the fake-result path above can't fix that,
// because 5.0 builds the list from these records, not the RPC result buffer. When the builder
// ingests an empty array, hand it the ships.txt pool instead: URN-A at +0 (same fields as the
// fake entitlements), class GUID at +0x58, state 0 at +0xC0 (owned -> the game's rental/expiry
// and URN-B validation paths all skip), rest zero. The pool is process-lifetime and the result
// object is never written, so nothing downstream frees our memory. Gated on the caller being
// the builder (5.0 range 0x5FEF2B0-0x5FF2D77; its ingest call site is 0x5FEFDC8).
static uintptr_t g_fakeArray[2] = {};

uintptr_t __fastcall Hook_EntitlementsArray(uintptr_t result) {
    const uintptr_t r = g_origEntitlementsArray(result);
    __try {
        if (Fleet_UseGameList()) return r;
        const uintptr_t begin = Rd<uintptr_t>(r), end = Rd<uintptr_t>(r + 8);
        if (begin != end) return r;   // the game's own records exist; never touch them
        const int n = g_shipsBuilt ? g_shipCount : 0;
        const uintptr_t ret = reinterpret_cast<uintptr_t>(_ReturnAddress());
        const uintptr_t base = reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
        const uintptr_t rva = ret - base;
        static volatile LONG diag = 0;
        if (InterlockedIncrement(&diag) <= 5)
            Log("[fleet-diag] entitlements array empty; caller rva=0x%llX (builder window 0x5FEF2B0-0x5FF2D77)",
                static_cast<unsigned long long>(rva));
        if (rva < 0x5FEF2B0 || rva >= 0x5FF2D77) return r;
        const int count = EnsureFleetShips();
        if (!count || !g_fakeEntitlements) return r;
        g_fakeArray[0] = reinterpret_cast<uintptr_t>(g_fakeEntitlements);
        g_fakeArray[1] = g_fakeArray[0] + static_cast<uintptr_t>(count) * kEntitlementSize;
        static volatile LONG reported = 0;
        if (InterlockedIncrement(&reported) <= 3)
            Log("[fleet] fabricating %d entitlement records for the 5.0 terminal list", count);
        return reinterpret_cast<uintptr_t>(g_fakeArray);
    } __except (EXCEPTION_EXECUTE_HANDLER) { return r; }
}

static int SlotShipIndex(uintptr_t slot) {
    __try {
        const uintptr_t urn = slot + kSlotUrn;
        if (Rd<uint16_t>(urn) != kUrnType || Rd<uint8_t>(urn + 0x20) != kUrnIdGuid) return -1;
        const uint64_t id = Rd<uint64_t>(urn + 0x10);
        AcquireSRWLockShared(&g_shipsLock);
        const int ship = IssuedFleetShip(id);
        ReleaseSRWLockShared(&g_shipsLock);
        return ship;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return -1;
    }
}

int FleetShipIndexOfUrnId(const uint64_t id[2]) {
    if (!id) return -1;
    uint64_t snapshot[2];
    // Engine memory may fault; finish all input reads before taking the ships lock.
    __try {
        snapshot[0] = Rd<uint64_t>(reinterpret_cast<uintptr_t>(id));
        snapshot[1] = Rd<uint64_t>(reinterpret_cast<uintptr_t>(id) + sizeof(uint64_t));
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return -1;
    }
    int ship = -1;
    AcquireSRWLockShared(&g_shipsLock);
    for (int i = 0; ship < 0 && i < 2; ++i)
        for (const uint64_t q : { snapshot[i], _byteswap_uint64(snapshot[i]) })
            if ((ship = IssuedFleetShip(q)) >= 0) break;
    ReleaseSRWLockShared(&g_shipsLock);
    return ship;
}

const char* FleetShipClass(int shipId) {
    AcquireSRWLockShared(&g_shipsLock);
    const char* name = shipId >= 0 && shipId < g_shipHistoryCount ? g_shipHistory[shipId].name : nullptr;
    ReleaseSRWLockShared(&g_shipsLock);
    return name;
}

const char* RequestShipFromAtc(uint64_t atcEntity, uint64_t player, const char* shipClass) {
    if (!g_getATCComp || !g_requestTakingOff) return "the ATC functions weren't found";
    __try {
        uint64_t handle[2] = {};
        g_getATCComp(handle, atcEntity);
        const uintptr_t atc = handle[0] & kPtrMask;
        if (!atc) return "this terminal has no spaceport ATC";
        if (!player) return "player not spawned";
        alignas(16) uint8_t location[32] = {};
        void* archetype = nullptr;
        void* padFilter = nullptr;
        g_strCtor(location, "");
        g_strCtor(&archetype, shipClass);
        g_strCtor(&padFilter, "");
        g_requestTakingOff(atc, player, location, 0, true, &archetype, &padFilter);
        g_strDtor(&padFilter);
        g_strDtor(&archetype);
        g_strDtor(location);
        return nullptr;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return "fault while asking the ATC";
    }
}

static void __fastcall Hook_RetrieveVehicle(uintptr_t asop, uintptr_t slot) {
    const int i = SlotShipIndex(slot);
    const char* cls = i >= 0 ? FleetShipClass(i) : nullptr;
    // With the ASOP Retrieve (fleet.cpp) on, the game's own retrieve runs: it reaches the ATC with
    // the stored ship, where asking the ATC directly for a class would lock the station's terminals.
    if (!cls || Fleet_RetrieveActive()) { g_origRetrieveVehicle(asop, slot); return; }
    uint64_t atc = 0;
    __try { atc = Rd<uint64_t>(asop + kAsopAtcId); } __except (EXCEPTION_EXECUTE_HANDLER) {}
    if (const char* err = RequestShipFromAtc(atc, LocalPlayerId(), cls))
        Log("[fleet] retrieve %s failed: %s", cls, err);
    else Log("[fleet] retrieve %s: asked the spaceport ATC for a hangar/pad", cls);
}
#endif
