#include "patches.h"
#include "hooks.h"
#include "spawner.h"
#include "teleport.h"
#include "sco/caps.h"
#include "sco/hook.h"
#include "sco/signatures.h"
#include "sco/game/features.h"
#include "sco/game/offline.h"

// Every address below is a sco-core signature row (sco/game/offline.h, plus features'
// offline.or_loop_bound); StartOffline resolves them before these patches change any byte. A patch
// runs only when its capability is ready.
namespace off = sco::game::offline;

template <typename Cap>
static const Cap* FindCap(const Cap* caps, size_t n, const char* name) {
    for (size_t i = 0; i < n; ++i)
        if (strcmp(caps[i].name, name) == 0) return &caps[i];
    return nullptr;
}

bool OfflineCapReady(const char* name) {
    size_t n = 0;
    sco::Result result = sco::Result::Unavailable;
    const off::Capability* caps = off::Capabilities(n);
    if (const off::Capability* c = FindCap(caps, n, name))
        result = sco::caps::SetFromSignatures(c->name, c->rows, c->count);
    else {
        const sco::game::features::Capability* fcaps = sco::game::features::Capabilities(n);
        const sco::game::features::Capability* f = FindCap(fcaps, n, name);
        if (!f) return false;
        result = sco::caps::SetFromSignatures(f->name, f->rows, f->count);
    }
    return result == sco::Result::Ok && sco::caps::Has(name);
}

void LogOfflinePatch(const char* name, const PatchStatus& st, const char* cap) {
    if (st.result == PatchResult::NotFound && !sco::caps::Has(cap))
        Log("[!] %s: not patched, %s isn't ready (see the [core] lines in mod.log)", name, cap);
    else
        LogPatch(name, st);
}

// Row "<base>.<k>" (numbered rows).
static uint8_t* SigN(const char* base, int k) {
    char id[64];
    snprintf(id, sizeof(id), "%s.%d", base, k);
    return sco::Sig(id);
}

static PatchStatus PatchIsOnlineStore() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.force_offline")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* hit = sco::Sig("offline.is_online_store");
    if (!hit || hit[0] != 0x44 || hit[1] != 0x88 || hit[2] != 0xA0) { st.result = PatchResult::NotFound; return st; }
    const uint8_t cleared[7] = { 0xC6, 0x80, hit[3], hit[4], hit[5], hit[6], 0x00 };
    st.sites = 1;
    if (!WriteCode(hit, cleared, sizeof(cleared), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = hit;
    return st;
}

static PatchStatus PatchChangeServerShardPersisted() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.change_server_shard_persisted")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* hit = sco::Sig("offline.change_server_shard_persisted");
    if (!hit) { st.result = PatchResult::NotFound; return st; }
    static const uint8_t kXorAlAl[2] = { 0x32, 0xC0 };
    st.sites = 1;
    if (!WriteCode(hit, kXorAlAl, sizeof(kXorAlAl), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = hit;
    return st;
}

using PlayerSessionInitFn  = uint64_t(__fastcall*)(void* self);
using PlayerAccountCtorFn  = void(__fastcall*)(void* account);
using PlayerAccountDtorFn  = void(__fastcall*)(void* account);
using OfflineStrCtorFn     = void*(__fastcall*)(void* out, const char* cstr);
using OfflineStrDtorFn     = void(__fastcall*)(void* str);
using CreateOfflineAcctFn = void(__fastcall*)(void* self, const void* usernameCryStr, void* outAccount);
using LocalSessionStartFn = void(__fastcall*)(void* self, const void* account);

static PlayerSessionInitFn g_origPlayerSessionInit = nullptr;
static PlayerAccountCtorFn g_playerAccountCtor     = nullptr;
static PlayerAccountDtorFn g_playerAccountDtor     = nullptr;
static OfflineStrCtorFn    g_offlineStrCtor        = nullptr;
static OfflineStrDtorFn    g_offlineStrDtor        = nullptr;

static uint64_t __fastcall Hook_PlayerSessionInit(void* self) {
    const uint64_t rc = g_origPlayerSessionInit(self);
    if (!self || !g_playerAccountCtor || !g_playerAccountDtor || !g_offlineStrCtor || !g_offlineStrDtor)
        return rc;
    const auto* bytes = static_cast<const uint8_t*>(self);
    void* const* vt = *reinterpret_cast<void* const* const*>(self);
    if (!vt || !vt[0x00 / 8] || !vt[0x18 / 8])
        return rc;

    // CPlayerSessionManager_Deprecated::m_accounts (std::unordered_map, _List._Mysize at +0x10).
    // 5.0.204: m_accounts at +0x28 (_Mysize at +0x38); 5.0.205: m_accounts at +0x18 (_Mysize at +0x28).
    // Read the exact m_accounts displacement from LocalSessionStart (vt[0]): lea rcx, [rsi + disp8].
    size_t accountsOff = 0x18;
    const auto* lss = static_cast<const uint8_t*>(vt[0x00 / 8]);
    for (size_t i = 0; i < 0xC0; ++i) {
        if (lss[i] == 0x48 && lss[i + 1] == 0x8D && lss[i + 2] == 0x4E &&
            lss[i + 4] == 0x48 && lss[i + 5] == 0x8D && lss[i + 6] == 0x54 && lss[i + 7] == 0x24) {
            accountsOff = lss[i + 3];
            break;
        }
    }
    // On 4.x (!IsOnline) Init() already inserts default_1; on 5.0+ that block was dead-code-eliminated.
    if (*reinterpret_cast<const uint64_t*>(bytes + accountsOff + 0x10) != 0)
        return rc;

    alignas(16) uint8_t username[32]{};
    g_offlineStrCtor(username, "default_1");

    alignas(16) uint8_t account[0x200]{};
    g_playerAccountCtor(account);

    reinterpret_cast<CreateOfflineAcctFn>(vt[0x18 / 8])(self, username, account);
    const uint32_t accountId  = *reinterpret_cast<const uint32_t*>(account + 0x20);
    const uint64_t playerGeid = *reinterpret_cast<const uint64_t*>(account + 0x50);
    const char*    token      = *reinterpret_cast<const char* const*>(account + 0x00);
    Log("[offline] seeded offline player account 'default_1' (accountId=%u playerGEID=%llu session=%.8s...)",
        accountId, static_cast<unsigned long long>(playerGeid), token ? token : "<null>");

    reinterpret_cast<LocalSessionStartFn>(vt[0x00 / 8])(self, account);

    g_playerAccountDtor(account);
    g_offlineStrDtor(username);
    return rc;
}

static PatchStatus PatchOfflinePlayerAccount() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.player_session_account")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* initFn = sco::Sig("offline.player_session_init");
    uint8_t* ctorFn = sco::Sig("offline.player_account_ctor");
    uint8_t* dtorFn = sco::Sig("offline.player_account_dtor");
    if (!initFn || !ctorFn || !dtorFn || ctorFn[0x14] != 0xE8 || dtorFn[0x22] != 0xE8) {
        st.result = PatchResult::NotFound;
        return st;
    }
    g_playerAccountCtor = reinterpret_cast<PlayerAccountCtorFn>(ctorFn);
    g_playerAccountDtor = reinterpret_cast<PlayerAccountDtorFn>(dtorFn);
    g_offlineStrCtor = reinterpret_cast<OfflineStrCtorFn>(ctorFn + 0x19 + Rel32(ctorFn + 0x15));
    g_offlineStrDtor = reinterpret_cast<OfflineStrDtorFn>(dtorFn + 0x27 + Rel32(dtorFn + 0x23));

    st.sites = 1;
    const sco::hook::Error e = sco::hook::InstallDetour(
        initFn, 0, reinterpret_cast<void*>(&Hook_PlayerSessionInit),
        reinterpret_cast<void**>(&g_origPlayerSessionInit));
    if (e != sco::hook::Error::None) {
        st.err = (e == sco::hook::Error::Protect) ? sco::hook::LastOsError() : 0;
        Log("[!] offline player account detour at 0x%p: %s", static_cast<void*>(initFn), sco::hook::ErrorName(e));
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    st.result = PatchResult::Applied;
    st.at = initFn;
    return st;
}

static PatchStatus PatchOfflineLocalServices() {
    PatchStatus st;
    st.expected = 2;
    if (!OfflineCapReady("offline.local_services")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* sites[2] = {
        sco::Sig("offline.entity_graph_db_getter"),
        sco::Sig("offline.freeform_var_getter"),
    };
    if (!sites[0] || !sites[1]) { st.result = PatchResult::NotFound; return st; }
    st.sites = 2;
    for (uint8_t* s : sites) {
        if (s[0] != 0x48 || s[1] != 0x8B || s[2] != 0x0D) { st.result = PatchResult::NotFound; return st; }
        const int32_t rel = Rel32(s + 3) + 8;
        if (!WriteCode(s + 3, reinterpret_cast<const uint8_t*>(&rel), sizeof(rel), st.err)) {
            st.result = PatchResult::ProtectFailed;
            return st;
        }
    }
    st.result = PatchResult::Applied;
    st.at = sites[0];
    return st;
}

[[maybe_unused]] static const uint8_t kNop6[] = { 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00 };
const uint8_t* g_isOnlineFlag;

static PatchStatus PatchHandshakeGate() {
    PatchStatus st;
    st.expected = off::kHandshakeSites;
    if (!OfflineCapReady("offline.handshake")) { st.result = PatchResult::NotFound; return st; }

    if constexpr (off::kHandshakeSites > 0) {
        uint8_t* sites[off::kHandshakeSites > 0 ? off::kHandshakeSites : 1] = {};
        for (int k = 1; k <= off::kHandshakeSites; ++k) sites[k - 1] = SigN("offline.handshake_gate", k) + off::kHandshakeJe;
        st.sites = off::kHandshakeSites;
        for (int k = 0; k < off::kHandshakeSites; ++k)
            if (!WriteCode(sites[k], kNop6, sizeof(kNop6), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
        st.at = sites[0];
    }
    uint8_t* onlineFlag = sco::Sig("offline.is_online_flag");
    g_isOnlineFlag = onlineFlag;
    if (!st.at) st.at = onlineFlag;
    st.result = PatchResult::Applied;
    return st;
}


static const uint8_t kNop5[] = { 0x0F, 0x1F, 0x44, 0x00, 0x00 };

static PatchStatus PatchMegamapCase() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.megamap_case")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* call = sco::Sig("offline.megamap_tolower_call");
    st.sites = 1;
    if (!WriteCode(call, kNop5, sizeof(kNop5), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = call;
    return st;
}

static bool BootIntoAllSystems() {
    char value[16] = {};
    const DWORD n = GetEnvironmentVariableA("SC_OFFLINE_BOOT_MAP", value, sizeof(value));
    return n > 0 && n < sizeof(value) && _stricmp(value, "PU_All") == 0;
}

static const char* BootCap() { return BootIntoAllSystems() ? "offline.boot_pu_all" : "offline.boot_pu"; }

static PatchStatus PatchBootIntoPU() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady(BootCap())) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.boot_frontend_request");
    const uint8_t* pu = BootIntoAllSystems() ? sco::Sig("offline.str_megamap_pu_all") + off::kMegaMapPuAllName
                                             : sco::Sig("offline.str_pu");
    const uint8_t* scDefault = sco::Sig("offline.str_sc_default");
    st.sites = 1;

    const int32_t relRules = static_cast<int32_t>(scDefault - (site + 7));
    const int32_t relMap   = static_cast<int32_t>(pu - (site + 14));
    uint8_t patched[14];
    memcpy(patched, site, sizeof(patched));
    memcpy(patched + 3, &relRules, 4);
    memcpy(patched + 10, &relMap, 4);
    if (!WriteCode(site, patched, sizeof(patched), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}


static bool BootIntoPURequested() {
    char value[16] = {};
    DWORD n = GetEnvironmentVariableA("SC_OFFLINE_BOOT_MAP", value, sizeof(value));
    return n > 0 && n < sizeof(value) && (_stricmp(value, "PU") == 0 || _stricmp(value, "PU_All") == 0);
}

static PatchStatus PatchOfflineDbPath() {
    PatchStatus st;
    st.expected = off::kOfflineDbSites;
    if (!OfflineCapReady("offline.db_path")) { st.result = PatchResult::NotFound; return st; }
    const uint8_t* user = sco::Sig("offline.str_user");
    uint8_t* sites[off::kOfflineDbSites] = {};
    for (int k = 1; k <= off::kOfflineDbSites; ++k) sites[k - 1] = SigN("offline.offline_db_path", k);
    st.sites = off::kOfflineDbSites;
    for (uint8_t* s : sites) {
        const int32_t rel = static_cast<int32_t>(user - (s + 7));
        uint8_t patched[7];
        memcpy(patched, s, 3);
        memcpy(patched + 3, &rel, 4);
        if (!WriteCode(s, patched, sizeof(patched), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    }
    st.result = PatchResult::Applied;
    st.at = sites[0];
    return st;
}


static PatchStatus PatchOrLoopBound() {
    namespace feat = sco::game::features;
    PatchStatus st;
    st.expected = feat::kOrLoopSites;
    if (!OfflineCapReady("offline.or_loop_bound")) { st.result = PatchResult::NotFound; return st; }
    static const uint8_t kFixed[] = { 0x41, 0x3B, 0x5D, 0x18, 0x90 };
    uint8_t* sites[feat::kOrLoopSites] = {};
    for (int k = 1; k <= feat::kOrLoopSites; ++k) sites[k - 1] = SigN("offline.or_loop_bound", k);
    st.sites = feat::kOrLoopSites;
    for (uint8_t* s : sites)
        if (!WriteCode(s + feat::kOrLoopPatch, kFixed, sizeof(kFixed), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = sites[0] + feat::kOrLoopPatch;
    return st;
}

// Needs the handshake patch (g_isOnlineFlag); the rows check that both gates read the byte after it.
static PatchStatus PatchAsopShardGate() {
    PatchStatus st;
    st.expected = 2;
    if (!g_isOnlineFlag || !OfflineCapReady("offline.asop_shard_gate")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* open  = sco::Sig("offline.asop_gate_open") + off::kAsopGateOpenJne;          // jne rel32 (6 bytes)
    uint8_t* valid = sco::Sig("offline.asop_gate_validation") + off::kAsopGateValidationJne;   // jne rel8
    st.sites = 2;

    uint8_t jmp[6] = { 0xE9, 0, 0, 0, 0, 0x90 };
    const int32_t rel = Rel32(open + 2) + 1;
    memcpy(jmp + 1, &rel, sizeof(rel));
    static const uint8_t kJmpShort[] = { 0xEB };
    if (!WriteCode(open, jmp, sizeof(jmp), st.err)
        || !WriteCode(valid, kJmpShort, sizeof(kJmpShort), st.err)) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    st.result = PatchResult::Applied;
    st.at = open;
    return st;
}

static PatchStatus PatchNoRestrictedAreaImpound() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.no_impound")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* f = sco::Sig("offline.restricted_area_impound");
    st.sites = 1;
    static const uint8_t kRet[] = { 0xC3 };
    if (!WriteCode(f, kRet, sizeof(kRet), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = f;
    return st;
}

static PatchStatus PatchOfflineMissionServices() {
    PatchStatus st;
    st.expected = 2;
    if (!OfflineCapReady("offline.mission_services")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* defaults[2] = { sco::Sig("offline.use_service_default"), sco::Sig("offline.use_online_mission_service_default") };
    st.sites = 2;
    static const uint8_t kOff[] = { 0x41, 0xB9, 0x00, 0x00, 0x00, 0x00 };
    for (uint8_t* d : defaults)
        if (!WriteCode(d, kOff, sizeof(kOff), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = defaults[0];
    return st;
}

struct StubObject { void* const* vtable; };
static const uint8_t* g_servicesGlobal = nullptr;
static void*      g_envVtable[4];
static void*      g_servicesVtable[64];
static void*      g_socialVtable[64];
static StubObject g_stubEnv      = { g_envVtable };
static StubObject g_stubServices = { g_servicesVtable };
static StubObject g_stubSocial   = { g_socialVtable };

static uintptr_t __fastcall StubReturnZero(uintptr_t) { return 0; }
static uintptr_t __fastcall StubSocialApi(uintptr_t) { return reinterpret_cast<uintptr_t>(&g_stubSocial); }
static bool __fastcall StubSameGroup(uintptr_t, const uint64_t* a, const uint64_t* b) { return a && b && *a == *b; }
static uintptr_t __fastcall ServicesOrStub(uintptr_t) {
    const uintptr_t env = *reinterpret_cast<const uintptr_t*>(g_servicesGlobal);
    if (env)
        if (const uintptr_t services = VCall<uintptr_t>(env, off::kEnvServicesSlot)) return services;
    return reinterpret_cast<uintptr_t>(&g_stubServices);
}

static PatchStatus PatchSocialGroupQueries() {
    PatchStatus st;
    st.expected = off::kSocialGroupSites;
    if (!OfflineCapReady("offline.social_group")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* sites[off::kSocialGroupSites];
    for (int k = 1; k <= off::kSocialGroupSites; ++k) sites[k - 1] = SigN("offline.social_group", k);
    const uint8_t* global = sco::Sig("offline.services_env");
    st.sites = off::kSocialGroupSites;
    uint8_t* slot = NearData(8);
    if (!slot) { st.result = PatchResult::ProtectFailed; return st; }
    g_servicesGlobal = global;
    for (void*& f : g_envVtable) f = reinterpret_cast<void*>(&StubReturnZero);
    for (void*& f : g_servicesVtable) f = reinterpret_cast<void*>(&StubReturnZero);
    for (void*& f : g_socialVtable) f = reinterpret_cast<void*>(&StubReturnZero);
    g_envVtable[off::kEnvServicesSlot / 8] = reinterpret_cast<void*>(&ServicesOrStub);
    g_servicesVtable[off::kSocialApiSlot / 8] = reinterpret_cast<void*>(&StubSocialApi);
    g_socialVtable[off::kSameGroupSlot / 8] = reinterpret_cast<void*>(&StubSameGroup);
    *reinterpret_cast<StubObject**>(slot) = &g_stubEnv;
    for (int i = 0; i < st.sites; ++i) {
        const int64_t rel = slot - (sites[i] + 7);
        if (rel < INT32_MIN || rel > INT32_MAX) { st.result = PatchResult::ProtectFailed; return st; }
        const int32_t rel32 = static_cast<int32_t>(rel);
        if (!WriteCode(sites[i] + 3, reinterpret_cast<const uint8_t*>(&rel32), 4, st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    }
    st.result = PatchResult::Applied;
    st.at = sites[0];
    return st;
}


static PatchStatus PatchServiceStreams() {
    // presence, analytics, trace, echo: echo has two stream functions.
    static const char* const kStreams[] = { "offline.service_stream.presence", "offline.service_stream.analytics",
                                            "offline.service_stream.trace", "offline.service_stream.echo.1",
                                            "offline.service_stream.echo.2" };
    PatchStatus st;
    st.expected = 4;
    if (!OfflineCapReady("offline.service_streams")) { st.result = PatchResult::NotFound; return st; }
    static const uint8_t kRet[] = { 0xC3 };
    for (const char* row : kStreams) {
        uint8_t* fn = sco::Sig(row);
        if (!WriteCode(fn, kRet, sizeof(kRet), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
        if (!st.at) st.at = fn;
    }
    st.sites = 4;
    st.result = PatchResult::Applied;
    return st;
}

static PatchStatus PatchRemoteConsoleLocal() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.remote_console")) { st.result = PatchResult::NotFound; return st; }
    st.at = sco::Sig("offline.remote_console_bind");
    st.sites = 1;
    static const uint8_t kLocalhost[] = { 0xB8, 0x7F, 0x00, 0x00, 0x01, 0x0F, 0x1F, 0x00 };
    if (!WriteCode(static_cast<uint8_t*>(st.at), kLocalhost, sizeof(kLocalhost), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    return st;
}

static PatchStatus PatchNoProfilerServer() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.profiler_server")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.profiler_listen_branch");
    st.sites = 1;
    static const uint8_t kJmp[] = { 0xEB };
    if (!WriteCode(site, kJmp, sizeof(kJmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}


static PatchStatus PatchLoginDataSkip() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.login_data_skip")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.login_data_skip");
    st.sites = 1;
    uint8_t jmp[6] = { 0xE9, 0, 0, 0, 0, 0x90 };
    const int32_t rel = Rel32(site + 2) + 1;
    memcpy(jmp + 1, &rel, sizeof(rel));
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}


static PatchStatus PatchLoginStatusBypass() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.login_status_bypass")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.login_status_bypass");
    st.sites = 1;
    static const uint8_t kReturnOne[] = { 0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3 };  // mov eax, 1; ret
    if (!WriteCode(site, kReturnOne, sizeof(kReturnOne), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}


static PatchStatus PatchSeedMissionScenarios() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.seed_mission_scenarios")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.seed_mission_scenarios");
    st.sites = 1;
    static const uint8_t kRet[] = { 0xC3 };
    if (!WriteCode(site, kRet, sizeof(kRet), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}


static PatchStatus PatchSeedDatabaseVersion() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.seed_database_version")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.seed_database_version");
    st.sites = 1;
    static const uint8_t kNop4[] = { 0x0F, 0x1F, 0x40, 0x00 };
    if (!WriteCode(site + 5, kNop4, sizeof(kNop4), st.err) ||
        !WriteCode(site + 21, kNop5, sizeof(kNop5), st.err)) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    st.result = PatchResult::Applied;
    st.at = site + 21;
    return st;
}

static PatchStatus PatchOcHierarchyBypass() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.oc_hierarchy_bypass")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* src = sco::Sig("offline.request_oc_hierarchy_data");
    uint8_t* dst = sco::Sig("offline.check_oc_hierarchy_data");
    st.sites = 1;
    uint8_t jmp[5] = { 0xE9, 0, 0, 0, 0 };
    const int32_t rel = static_cast<int32_t>(dst - (src + 5));
    memcpy(jmp + 1, &rel, sizeof(rel));
    if (!WriteCode(src, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = src;
    return st;
}

static PatchStatus PatchWaitOcHierarchyBypass() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.wait_oc_hierarchy")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.request_and_wait_oc_hierarchy");
    st.sites = 1;
    // mov rax, rdx; mov byte ptr [rax], 1; mov dword ptr [rax + 8], 0; ret
    static const uint8_t kDone[] = { 0x48, 0x89, 0xD0, 0xC6, 0x00, 0x01, 0xC7, 0x40, 0x08, 0x00, 0x00, 0x00, 0x00, 0xC3 };
    if (!WriteCode(site, kDone, sizeof(kDone), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}


static PatchStatus PatchRegisterOcHierarchyBypass() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.register_oc_hierarchy")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.register_oc_hierarchy");
    st.sites = 1;
    static const uint8_t kJumpToOnlineCheck[] = { 0xEB, 0x37 };
    if (!WriteCode(site, kJumpToOnlineCheck, sizeof(kJumpToOnlineCheck), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchSpawnNodeIdBypass() {
    PatchStatus st;
    st.expected = 4;
    if (!OfflineCapReady("offline.spawn_node_id")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* sites[3] = {
        SigN("offline.spawn_node_id", 1),
        SigN("offline.spawn_node_id", 2),
        SigN("offline.spawn_node_id", 3),
    };
    uint8_t* geidSite = sco::Sig("offline.spawn_geid");
    st.sites = 4;
    static const uint8_t kJmp = 0xEB;
    for (uint8_t* s : sites)
        if (!WriteCode(s, &kJmp, 1, st.err)) { st.result = PatchResult::ProtectFailed; return st; }

    static const uint8_t kExpected[6] = { 0x48, 0x89, 0x7C, 0x24, 0x30, 0x75 };
    if (memcmp(geidSite - 5, kExpected, sizeof(kExpected)) == 0) {
        uint8_t* cave = NearData(48);
        if (!cave) { st.result = PatchResult::ProtectFailed; return st; }
        uint8_t* patchAt = geidSite - 5;
        uint8_t* target = geidSite + 2 + static_cast<int8_t>(geidSite[1]);
        const intptr_t dCave = cave - (patchAt + 5);
        if (dCave < INT32_MIN || dCave > INT32_MAX) { st.result = PatchResult::ProtectFailed; return st; }

        uint8_t stub[48]{};
        size_t n = 0;
        // mov qword ptr [rsp + 0x30], rdi
        stub[n++] = 0x48; stub[n++] = 0x89; stub[n++] = 0x7C; stub[n++] = 0x24; stub[n++] = 0x30;
        // cmp qword ptr [rax + 8], 0
        stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0x78; stub[n++] = 0x08; stub[n++] = 0x00;
        // jne +14 (skip mov rcx, imm64; mov [rax+8], rcx)
        stub[n++] = 0x75; stub[n++] = 0x0E;
        // mov rcx, 299999999999ULL
        stub[n++] = 0x48; stub[n++] = 0xB9;
        const uint64_t kOfflineGeid = 299999999999ULL;
        memcpy(stub + n, &kOfflineGeid, 8); n += 8;
        // mov qword ptr [rax + 8], rcx
        stub[n++] = 0x48; stub[n++] = 0x89; stub[n++] = 0x48; stub[n++] = 0x08;
        const intptr_t dBack = target - (cave + n + 5);
        if (dBack < INT32_MIN || dBack > INT32_MAX) { st.result = PatchResult::ProtectFailed; return st; }
        stub[n++] = 0xE9;
        const int32_t relBack = static_cast<int32_t>(dBack);
        memcpy(stub + n, &relBack, 4); n += 4;
        if (!WriteCode(cave, stub, n, st.err)) { st.result = PatchResult::ProtectFailed; return st; }

        uint8_t jmp[7] = { 0xE9, 0, 0, 0, 0, 0x90, 0x90 };
        const int32_t relCave = static_cast<int32_t>(dCave);
        memcpy(jmp + 1, &relCave, 4);
        if (!WriteCode(patchAt, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    } else {
        if (!WriteCode(geidSite, &kJmp, 1, st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    }
    st.result = PatchResult::Applied;
    st.at = sites[0];
    return st;
}

static PatchStatus PatchWaitQueryPlayerData() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.wait_query_player_data")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.wait_query_player_data");
    st.sites = 1;
    // mov rax, rdx; mov byte ptr [rax], 1; mov dword ptr [rax + 8], 0; ret
    static const uint8_t kDone[] = { 0x48, 0x89, 0xD0, 0xC6, 0x00, 0x01, 0xC7, 0x40, 0x08, 0x00, 0x00, 0x00, 0x00, 0xC3 };
    if (!WriteCode(site, kDone, sizeof(kDone), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchAiPriorityStub(const char* cap, const char* checkSig, const char* unlockSig, size_t stolen) {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady(cap)) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig(checkSig);
    uint8_t* unlock = sco::Sig(unlockSig);
    st.sites = 1;
    if (stolen < 5 || stolen > 15) { st.result = PatchResult::ProtectFailed; return st; }
    uint8_t* cave = NearData(14 + stolen);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }

    auto rel32Ok = [](intptr_t d) { return d >= INT32_MIN && d <= INT32_MAX; };
    const intptr_t dUnlock = unlock - (cave + 9);
    const intptr_t dBack = (site + stolen) - (cave + 9 + stolen + 5);
    const intptr_t dCave = cave - (site + 5);
    if (!rel32Ok(dUnlock) || !rel32Ok(dBack) || !rel32Ok(dCave)) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }

    uint8_t stub[32]{};
    stub[0] = 0x48; stub[1] = 0x85; stub[2] = 0xC0;                          // test rax, rax
    stub[3] = 0x0F; stub[4] = 0x84;                                          // jz unlock
    const int32_t rUnlock = static_cast<int32_t>(dUnlock);
    memcpy(stub + 5, &rUnlock, 4);
    memcpy(stub + 9, site, stolen);
    stub[9 + stolen] = 0xE9;                                                 // jmp site+stolen
    const int32_t rBack = static_cast<int32_t>(dBack);
    memcpy(stub + 9 + stolen + 1, &rBack, 4);
    memcpy(cave, stub, 9 + stolen + 5);

    uint8_t jmp[15]{};
    jmp[0] = 0xE9;
    const int32_t rCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &rCave, 4);
    for (size_t i = 5; i < stolen; ++i) jmp[i] = 0x90;
    if (!WriteCode(site, jmp, stolen, st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchAiPriorityNullGuard() {
    return PatchAiPriorityStub("offline.ai_priority_null_guard", "offline.ai_priority_null_check", "offline.ai_priority_unlock", 7);
}

static PatchStatus PatchAiPriorityLookupGuard() {
    return PatchAiPriorityStub("offline.ai_priority_lookup_guard", "offline.ai_priority_lookup_null_check", "offline.ai_priority_lookup_unlock", 8);
}

static PatchStatus PatchResolveSpawnLocationFallback() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.resolve_spawn_location_fallback")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* disp = sco::Sig("offline.resolve_spawn_location_invalid_jump");
    uint8_t* fallback = sco::Sig("offline.resolve_spawn_location_fallback");
    st.sites = 1;
    const intptr_t d = fallback - (disp + 4);
    if (d < INT32_MIN || d > INT32_MAX) { st.result = PatchResult::ProtectFailed; return st; }
    const int32_t rel = static_cast<int32_t>(d);
    if (!WriteCode(disp, reinterpret_cast<const uint8_t*>(&rel), sizeof(rel), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = disp;
    return st;
}

static uintptr_t g_replicationModelGlobal = 0;
static uintptr_t g_replicationModelVtable = 0;
static uintptr_t g_entitySystemGlobal = 0;
static uintptr_t g_findEntityByNameAddr = 0;
static uintptr_t g_gEnvPtr = 0;
static uintptr_t g_pGameGlobal = 0;
static uintptr_t g_loadingScreenFlagGlobal = 0;
static DWORD g_spawnDiagStartMs = 0;
static bool g_spawnDiagDone = false;
static uint64_t __cdecl SeedAndGetClientActorId(uintptr_t gEnv, uint64_t currentId);

static bool IsReadablePtr(uintptr_t addr, size_t size) {
    if (addr < 0x10000) return false;
    MEMORY_BASIC_INFORMATION mbi{};
    if (VirtualQuery(reinterpret_cast<const void*>(addr), &mbi, sizeof(mbi)) != sizeof(mbi)) return false;
    if (mbi.State != MEM_COMMIT) return false;
    const DWORD prot = mbi.Protect & 0xFF;
    if (prot == PAGE_NOACCESS || prot == PAGE_EXECUTE) return false;
    return addr + size <= reinterpret_cast<uintptr_t>(mbi.BaseAddress) + mbi.RegionSize;
}

static bool IsReplicationModel(uintptr_t ptr) {
    return g_replicationModelVtable && IsReadablePtr(ptr, 0x8148) &&
           *reinterpret_cast<const uintptr_t*>(ptr) == g_replicationModelVtable;
}

static void ScanRepTreeForSpawn(uintptr_t node, int depth, int modelIdx, uint64_t& outSolarSystem) {
    if (outSolarSystem || !IsReadablePtr(node, 0x58) || depth > 1) return;
    const uint64_t* begin = *reinterpret_cast<const uint64_t* const*>(node + 0x48);
    const uint64_t* end   = *reinterpret_cast<const uint64_t* const*>(node + 0x50);
    if (!begin || !end || end < begin || (end - begin) > 8192) return;
    for (const uint64_t* it = begin; it < end && !outSolarSystem; ++it) {
        const uintptr_t ent = static_cast<uintptr_t>(*it & 0x0000FFFFFFFFFFFFULL);
        if (!IsReadablePtr(ent, 0x58)) continue;
        const uint32_t flags = *reinterpret_cast<const uint32_t*>(ent + 0x8);
        const uint32_t flagsC = *reinterpret_cast<const uint32_t*>(ent + 0xC);
        if ((flags & (1u << 13)) && !(flags & 0x1000028u)) {
            const uint64_t id = *reinterpret_cast<const uint64_t*>(ent);
            const uint32_t crc = *reinterpret_cast<const uint32_t*>(ent + 0x1C);
            if (crc == 0x479C0D1Du && id != 0) {
                Log("[offline] model[%d] SolarSystem id=%llu flags8=0x%X flagsC=0x%X",
                    modelIdx, static_cast<unsigned long long>(id), flags, flagsC);
                outSolarSystem = id;
                return;
            }
            ScanRepTreeForSpawn(ent, depth + 1, modelIdx, outSolarSystem);
        }
    }
}

static uintptr_t FindEntByNameDirect(const char* name) {
    if (!g_entitySystemGlobal || !g_findEntityByNameAddr || !name || !*name) return 0;
    const uintptr_t es = *reinterpret_cast<const uintptr_t*>(g_entitySystemGlobal);
    if (!IsReadablePtr(es, 0x20)) return 0;
    uint64_t handle = 0;
    using FindFn = void(__fastcall*)(uintptr_t, uint64_t*, const char*);
    reinterpret_cast<FindFn>(g_findEntityByNameAddr)(es, &handle, name);
    const uintptr_t ent = static_cast<uintptr_t>(handle & 0x0000FFFFFFFFFFFFULL);
    return IsReadablePtr(ent, 0x200) ? ent : 0;
}

static uint64_t __cdecl GetFallbackSolarSystemId(uintptr_t* pSpawnData) {
    uint64_t solarSystemId = 0;

    if (g_replicationModelGlobal && g_replicationModelVtable) {
        const uintptr_t repNet = *reinterpret_cast<const uintptr_t*>(g_replicationModelGlobal);
        if (IsReadablePtr(repNet, 0x6B0)) {
            const uintptr_t ctxs[2] = {
                *reinterpret_cast<const uintptr_t*>(repNet + 0x6A0),
                *reinterpret_cast<const uintptr_t*>(repNet + 0x690),
            };
            for (int ci = 0; ci < 2 && !solarSystemId; ++ci) {
                const uintptr_t ctx = ctxs[ci];
                if (!IsReadablePtr(ctx, 0xB8)) continue;
                const uintptr_t candidates[3] = {
                    ctx,
                    *reinterpret_cast<const uintptr_t*>(ctx + 0xB0),
                    *reinterpret_cast<const uintptr_t*>(ctx + 0x8),
                };
                for (uintptr_t model : candidates) {
                    if (!IsReplicationModel(model)) continue;
                    const uintptr_t root = static_cast<uintptr_t>(*reinterpret_cast<const uint64_t*>(model + 0x8140) & 0x0000FFFFFFFFFFFFULL);
                    ScanRepTreeForSpawn(root, 0, ci, solarSystemId);
                    if (solarSystemId) break;
                }
            }
        }
    }

    if (pSpawnData && IsReadablePtr(reinterpret_cast<uintptr_t>(pSpawnData), 8)) {
        const uintptr_t data = *pSpawnData;
        if (IsReadablePtr(data, 0x1D0)) {
            static const char* const kBodies[] = { "pyro1", "nyx1", "OOC_Stanton_2_Crusader" };
            Log("[offline] spawn lookup: esGlobal=0x%llX findFn=0x%llX",
                static_cast<unsigned long long>(g_entitySystemGlobal),
                static_cast<unsigned long long>(g_findEntityByNameAddr));
            for (const char* nm : kBodies) {
                const uintptr_t ent = FindEntByNameDirect(nm);
                Log("[offline] FindEntByNameDirect(%s) -> 0x%llX", nm, static_cast<unsigned long long>(ent));
                if (!ent) continue;
                using GetZoneFn = uintptr_t(__fastcall*)(uintptr_t);
                const uintptr_t vt = *reinterpret_cast<const uintptr_t*>(ent);
                const uintptr_t zone = IsReadablePtr(vt + 0x6C8, 8)
                    ? (*reinterpret_cast<GetZoneFn const*>(vt + 0x6C8))(ent) : 0;
                Log("[offline]   zone(0x6C8)=0x%llX", static_cast<unsigned long long>(zone));
                if (IsReadablePtr(vt + 0x318, 8)) {
                    double world[3] = {};
                    Vec3Out(ent, 0x318, world);
                    double* pos = reinterpret_cast<double*>(data + 0x1A8);
                    pos[0] = world[0]; pos[1] = world[1]; pos[2] = world[2] + 2000000.0;
                    Log("[offline] fallback spawn pos=(%.1f, %.1f, %.1f) near %s", pos[0], pos[1], pos[2], nm);
                    break;
                }
            }
        }
    }

    if (g_gEnvPtr) SeedAndGetClientActorId(g_gEnvPtr, 0);
    if (!g_spawnDiagStartMs) g_spawnDiagStartMs = GetTickCount();

    if (solarSystemId) {
        Log("[offline] fallback solar system root EntityId: %llu", static_cast<unsigned long long>(solarSystemId));
        return solarSystemId;
    }
    Log("[!] fallback solar system root not found in replication model; using 1");
    return 1;
}

static PatchStatus PatchSolarSystemFallback() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.solar_system_fallback")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.solar_system_fallback");
    g_replicationModelGlobal = reinterpret_cast<uintptr_t>(sco::Sig("offline.replication_model"));
    g_replicationModelVtable = reinterpret_cast<uintptr_t>(sco::Sig("offline.replication_model_vtable"));
    st.sites = 1;

    // 12-byte site: `lea rcx, fatal_msg` (7) + `call CryFatalError` (5).
    // Jump to a NearData stub that calls GetFallbackSolarSystemId() -> rdi, then jumps to site + 12.
    uint8_t* cave = NearData(64);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }
    const intptr_t dCave = cave - (site + 5);
    if (dCave < INT32_MIN || dCave > INT32_MAX) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t stub[64]{};
    size_t n = 0;
    // push rax, rcx, rdx, r8, r9, r10, r11 (7 pushes = 56 bytes, rsp was 0-mod-16 -> now 8-mod-16; sub 0x28 restores 0-mod-16)
    stub[n++] = 0x50;                         // push rax
    stub[n++] = 0x51;                         // push rcx
    stub[n++] = 0x52;                         // push rdx
    stub[n++] = 0x41; stub[n++] = 0x50;       // push r8
    stub[n++] = 0x41; stub[n++] = 0x51;       // push r9
    stub[n++] = 0x41; stub[n++] = 0x52;       // push r10
    stub[n++] = 0x41; stub[n++] = 0x53;       // push r11
    stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0xEC; stub[n++] = 0x28; // sub rsp, 0x28
    stub[n++] = 0x48; stub[n++] = 0x89; stub[n++] = 0xD9;                   // mov rcx, rbx (SpawnData**)
    stub[n++] = 0x48; stub[n++] = 0xB8;       // mov rax, imm64
    const uint64_t fnAddr = reinterpret_cast<uint64_t>(&GetFallbackSolarSystemId);
    memcpy(stub + n, &fnAddr, 8); n += 8;
    stub[n++] = 0xFF; stub[n++] = 0xD0;       // call rax
    stub[n++] = 0x48; stub[n++] = 0x89; stub[n++] = 0xC7; // mov rdi, rax
    stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0xC4; stub[n++] = 0x28; // add rsp, 0x28
    stub[n++] = 0x41; stub[n++] = 0x5B;       // pop r11
    stub[n++] = 0x41; stub[n++] = 0x5A;       // pop r10
    stub[n++] = 0x41; stub[n++] = 0x59;       // pop r9
    stub[n++] = 0x41; stub[n++] = 0x58;       // pop r8
    stub[n++] = 0x5A;                         // pop rdx
    stub[n++] = 0x59;                         // pop rcx
    stub[n++] = 0x58;                         // pop rax
    const intptr_t dBack = (site + 12) - (cave + n + 5);
    if (dBack < INT32_MIN || dBack > INT32_MAX) { st.result = PatchResult::ProtectFailed; return st; }
    stub[n++] = 0xE9;
    const int32_t rBack = static_cast<int32_t>(dBack);
    memcpy(stub + n, &rBack, 4); n += 4;
    memcpy(cave, stub, n);

    uint8_t jmp[12]{};
    jmp[0] = 0xE9;
    const int32_t rCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &rCave, 4);
    for (size_t i = 5; i < sizeof(jmp); ++i) jmp[i] = 0x90;
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchMissionPlayerShard() {
    PatchStatus st;
    st.expected = 2;
    if (!OfflineCapReady("offline.mission_player_shard")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* sites[2] = {
        sco::Sig("offline.mission_player_join_shard"),
        sco::Sig("offline.mission_player_leave_shard"),
    };
    st.sites = 2;
    for (uint8_t* s : sites) {
        uint8_t jmp[6] = { 0xE9, 0, 0, 0, 0, 0x90 };
        const int32_t rel = Rel32(s + 2) + 1;
        memcpy(jmp + 1, &rel, sizeof(rel));
        if (!WriteCode(s, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    }
    st.result = PatchResult::Applied;
    st.at = sites[0];
    return st;
}

static PatchStatus PatchCreatePlayerStreamingBubble() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.create_player_streaming_bubble")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.create_player_streaming_bubble");
    st.sites = 1;
    uint8_t jmp[6] = { 0xE9, 0, 0, 0, 0, 0x90 };
    const int32_t rel = Rel32(site + 2) + 1;
    memcpy(jmp + 1, &rel, sizeof(rel));
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchSetNodeNullGuard() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.set_node_null_guard")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.set_node_null_guard");
    st.sites = 1;
    uint8_t* cave = NearData(24);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }
    const intptr_t dCave = cave - (site + 5);
    const intptr_t dBack = (site + 5) - (cave + 16);
    if (dCave < INT32_MIN || dCave > INT32_MAX || dBack < INT32_MIN || dBack > INT32_MAX) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    uint8_t stub[16] = {
        0x48, 0x85, 0xD2,             // test rdx, rdx
        0x75, 0x01,                   // jne +1
        0xC3,                         // ret
        0x48, 0x89, 0x5C, 0x24, 0x10, // mov qword ptr [rsp + 0x10], rbx
        0xE9, 0, 0, 0, 0              // jmp site + 5
    };
    const int32_t relBack = static_cast<int32_t>(dBack);
    memcpy(stub + 12, &relBack, 4);
    if (!WriteCode(cave, stub, sizeof(stub), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    uint8_t jmp[5] = { 0xE9, 0, 0, 0, 0 };
    const int32_t relCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &relCave, 4);
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchJccRel32ToJmp(const char* cap, const char* sig) {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady(cap)) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig(sig);
    st.sites = 1;
    uint8_t jmp[6] = { 0xE9, 0, 0, 0, 0, 0x90 };
    const int32_t rel = Rel32(site + 2) + 1;
    memcpy(jmp + 1, &rel, sizeof(rel));
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchWaitClientPlayer() {
    return PatchJccRel32ToJmp("offline.wait_client_player", "offline.wait_client_player");
}

static PatchStatus PatchWaitClientActor() {
    return PatchJccRel32ToJmp("offline.wait_client_actor", "offline.wait_client_actor");
}

static PatchStatus PatchWaitGameRulesSpawningModule() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.wait_gamerules_spawning_module")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.wait_gamerules_spawning_module");
    st.sites = 1;
    static const uint8_t kDone[] = { 0x48, 0x89, 0xD0, 0xC6, 0x00, 0x01, 0xC7, 0x40, 0x08, 0x00, 0x00, 0x00, 0x00, 0xC3 };
    if (!WriteCode(site, kDone, sizeof(kDone), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchNop2(const char* cap, const char* sig) {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady(cap)) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig(sig);
    st.sites = 1;
    static const uint8_t kNops[2] = { 0x90, 0x90 };
    if (!WriteCode(site, kNops, sizeof(kNops), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static void __cdecl SeedEstablishContextGeid(uintptr_t connData) {
    if (IsReadablePtr(connData + 0x18, 8)) {
        uint64_t* pGeid = reinterpret_cast<uint64_t*>(connData + 0x18);
        if (*pGeid == 0) {
            *pGeid = 299999999999ULL;
            Log("[offline] SeedEstablishContextGeid: seeded playerGEID=%llu on connData=0x%llX",
                static_cast<unsigned long long>(*pGeid),
                static_cast<unsigned long long>(connData));
        }
    }
}

static PatchStatus PatchEstablishContextGeid() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.establish_context_geid")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.establish_context_geid");
    st.sites = 1;
    uint8_t* cave = NearData(64);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t stub[64]{};
    size_t n = 0;
    // Save volatile regs + args (6 pushes = 48B; rsp at entry was 8-mod-16 -> 8-mod-16; sub 0x28 -> 0-mod-16)
    stub[n++] = 0x51;                   // push rcx
    stub[n++] = 0x52;                   // push rdx
    stub[n++] = 0x41; stub[n++] = 0x50; // push r8
    stub[n++] = 0x41; stub[n++] = 0x51; // push r9
    stub[n++] = 0x41; stub[n++] = 0x52; // push r10
    stub[n++] = 0x41; stub[n++] = 0x53; // push r11
    stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0xEC; stub[n++] = 0x28; // sub rsp, 0x28
    stub[n++] = 0x4C; stub[n++] = 0x89; stub[n++] = 0xC1;                   // mov rcx, r8
    stub[n++] = 0x48; stub[n++] = 0xB8;                                     // mov rax, imm64
    const uint64_t fnAddr = reinterpret_cast<uint64_t>(&SeedEstablishContextGeid);
    memcpy(stub + n, &fnAddr, 8); n += 8;
    stub[n++] = 0xFF; stub[n++] = 0xD0;                                     // call rax
    stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0xC4; stub[n++] = 0x28; // add rsp, 0x28
    stub[n++] = 0x41; stub[n++] = 0x5B; // pop r11
    stub[n++] = 0x41; stub[n++] = 0x5A; // pop r10
    stub[n++] = 0x41; stub[n++] = 0x59; // pop r9
    stub[n++] = 0x41; stub[n++] = 0x58; // pop r8
    stub[n++] = 0x5A;                   // pop rdx
    stub[n++] = 0x59;                   // pop rcx
    // Original 10 bytes: mov [rsp+8], rbx; mov [rsp+0x10], rdi
    memcpy(stub + n, site, 10); n += 10;
    const intptr_t dBack = (site + 10) - (cave + n + 5);
    const intptr_t dCave = cave - (site + 5);
    if (dBack < INT32_MIN || dBack > INT32_MAX || dCave < INT32_MIN || dCave > INT32_MAX) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    stub[n++] = 0xE9;
    const int32_t rBack = static_cast<int32_t>(dBack);
    memcpy(stub + n, &rBack, 4); n += 4;
    if (!WriteCode(cave, stub, n, st.err)) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t jmp[10] = { 0xE9, 0, 0, 0, 0, 0x90, 0x90, 0x90, 0x90, 0x90 };
    const int32_t rCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &rCave, 4);
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchWorldBuilderUpdatePlanet() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.worldbuilder_update_planet")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.worldbuilder_update_planet");
    st.sites = 1;
    static const uint8_t kRet = 0xC3;
    if (!WriteCode(site, &kRet, 1, st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchResourceAddRefNullGuard() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.resource_addref_null_guard")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.resource_addref_null_guard");
    st.sites = 1;
    uint8_t* cave = NearData(24);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t stub[24]{};
    size_t n = 0;
    stub[n++] = 0x48; stub[n++] = 0x85; stub[n++] = 0xC9; // test rcx, rcx
    stub[n++] = 0x75; stub[n++] = 0x03;                   // jnz +3
    stub[n++] = 0x31; stub[n++] = 0xC0;                   // xor eax, eax
    stub[n++] = 0xC3;                                     // ret
    stub[n++] = 0x40; stub[n++] = 0x53;                   // push rbx
    stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0xEC; stub[n++] = 0x40; // sub rsp, 0x40
    const intptr_t dBack = (site + 6) - (cave + n + 5);
    const intptr_t dCave = cave - (site + 5);
    if (dBack < INT32_MIN || dBack > INT32_MAX || dCave < INT32_MIN || dCave > INT32_MAX) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    stub[n++] = 0xE9;
    const int32_t rBack = static_cast<int32_t>(dBack);
    memcpy(stub + n, &rBack, 4); n += 4;
    if (!WriteCode(cave, stub, n, st.err)) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t jmp[6] = { 0xE9, 0, 0, 0, 0, 0x90 };
    const int32_t rCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &rCave, 4);
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchSetLocalPlayerId() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.set_local_player_id")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.set_local_player_id");
    st.sites = 1;
    uint8_t* cave = NearData(32);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t stub[32]{};
    size_t n = 0;
    memcpy(stub + n, site, 4); n += 4; // 5.0.204: mov rdx, [rdi+0x10] / 5.0.205: mov rdx, [rcx+0x10]
    stub[n++] = 0x48; stub[n++] = 0x85; stub[n++] = 0xD2;                   // test rdx, rdx
    stub[n++] = 0x75; stub[n++] = 0x0A;                                     // jnz +10
    stub[n++] = 0x48; stub[n++] = 0xBA;                                     // movabs rdx, kOfflineGeid
    const uint64_t kGeid = 299999999999ULL;
    memcpy(stub + n, &kGeid, 8); n += 8;
    memcpy(stub + n, site + 4, 3); n += 3; // 5.0.204: mov rax, [rcx] / 5.0.205: mov rcx, r8
    const intptr_t dBack = (site + 7) - (cave + n + 5);
    const intptr_t dCave = cave - (site + 5);
    if (dBack < INT32_MIN || dBack > INT32_MAX || dCave < INT32_MIN || dCave > INT32_MAX) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    stub[n++] = 0xE9;
    const int32_t rBack = static_cast<int32_t>(dBack);
    memcpy(stub + n, &rBack, 4); n += 4;
    if (!WriteCode(cave, stub, n, st.err)) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t jmp[7] = { 0xE9, 0, 0, 0, 0, 0x90, 0x90 };
    const int32_t rCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &rCave, 4);
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchInitActionMapClientPlayer() {
    return PatchNop2("offline.init_action_map_client_player", "offline.init_action_map_client_player");
}

static uint64_t __cdecl SeedAndGetClientActorId(uintptr_t gEnv, uint64_t currentId) {
    if (!g_gEnvPtr && gEnv) g_gEnvPtr = gEnv;
    if (currentId) return currentId;
    static bool s_logged = false;
    const uintptr_t p50 = IsReadablePtr(gEnv + 0x50, 8) ? *reinterpret_cast<const uintptr_t*>(gEnv + 0x50) : 0;
    const uintptr_t p38 = IsReadablePtr(p50 + 0x38, 8) ? *reinterpret_cast<const uintptr_t*>(p50 + 0x38) : 0;
    const uintptr_t p28 = IsReadablePtr(p38 + 0x28, 8) ? *reinterpret_cast<const uintptr_t*>(p38 + 0x28) : 0;
    if (p50 && !s_logged) {
        s_logged = true;
        Log("[offline] GetClientActorHandle chain: gEnv=0x%llX p50=0x%llX p38=0x%llX p28=0x%llX",
            static_cast<unsigned long long>(gEnv),
            static_cast<unsigned long long>(p50),
            static_cast<unsigned long long>(p38),
            static_cast<unsigned long long>(p28));
    }
    if (IsReadablePtr(p28 + 0x18, 8)) {
        uint64_t* pId = reinterpret_cast<uint64_t*>(p28 + 0x18);
        if (*pId == 0) *pId = 299999999999ULL;
    }
    return 299999999999ULL;
}

static PatchStatus PatchGetClientActorHandle() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.get_client_actor_handle")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.get_client_actor_handle");
    st.sites = 1;
    uint8_t* pEntSys = site + 7 + Rel32(site + 3);
    g_entitySystemGlobal = reinterpret_cast<uintptr_t>(pEntSys);
    g_findEntityByNameAddr = reinterpret_cast<uintptr_t>(sco::Sig("spawn.find_entity_by_name"));
    uint8_t* cave = NearData(64);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t stub[64]{};
    size_t n = 0;
    // push rcx, rdx, r9, r10, r11 (5 pushes = 40B; rsp was 0-mod-16 -> now 8-mod-16; sub 0x28 -> 0-mod-16)
    stub[n++] = 0x51;                   // push rcx
    stub[n++] = 0x52;                   // push rdx
    stub[n++] = 0x41; stub[n++] = 0x51; // push r9
    stub[n++] = 0x41; stub[n++] = 0x52; // push r10
    stub[n++] = 0x41; stub[n++] = 0x53; // push r11
    stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0xEC; stub[n++] = 0x28; // sub rsp, 0x28
    stub[n++] = 0x4C; stub[n++] = 0x89; stub[n++] = 0xC2;                   // mov rdx, r8
    stub[n++] = 0x48; stub[n++] = 0xB8;                                     // mov rax, imm64
    const uint64_t fnAddr = reinterpret_cast<uint64_t>(&SeedAndGetClientActorId);
    memcpy(stub + n, &fnAddr, 8); n += 8;
    stub[n++] = 0xFF; stub[n++] = 0xD0;                                     // call rax
    stub[n++] = 0x49; stub[n++] = 0x89; stub[n++] = 0xC0;                   // mov r8, rax
    stub[n++] = 0x48; stub[n++] = 0x83; stub[n++] = 0xC4; stub[n++] = 0x28; // add rsp, 0x28
    stub[n++] = 0x41; stub[n++] = 0x5B; // pop r11
    stub[n++] = 0x41; stub[n++] = 0x5A; // pop r10
    stub[n++] = 0x41; stub[n++] = 0x59; // pop r9
    stub[n++] = 0x5A;                   // pop rdx
    stub[n++] = 0x59;                   // pop rcx
    // mov rcx, qword ptr [pEntSys]
    stub[n++] = 0x48; stub[n++] = 0x8B; stub[n++] = 0x0D;
    const intptr_t dEnt = pEntSys - (cave + n + 4);
    if (dEnt < INT32_MIN || dEnt > INT32_MAX) { st.result = PatchResult::ProtectFailed; return st; }
    const int32_t rEnt = static_cast<int32_t>(dEnt);
    memcpy(stub + n, &rEnt, 4); n += 4;
    // jmp site + 7
    const intptr_t dBack = (site + 7) - (cave + n + 5);
    const intptr_t dCave = cave - (site + 5);
    if (dBack < INT32_MIN || dBack > INT32_MAX || dCave < INT32_MIN || dCave > INT32_MAX) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    stub[n++] = 0xE9;
    const int32_t rBack = static_cast<int32_t>(dBack);
    memcpy(stub + n, &rBack, 4); n += 4;
    if (!WriteCode(cave, stub, n, st.err)) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t jmp[7] = { 0xE9, 0, 0, 0, 0, 0x90, 0x90 };
    const int32_t rCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &rCave, 4);
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus PatchGrantPlayerOwnedTokens() {
    PatchStatus st;
    st.expected = 1;
    if (!OfflineCapReady("offline.grant_player_owned_tokens")) { st.result = PatchResult::NotFound; return st; }
    uint8_t* site = sco::Sig("offline.grant_player_owned_tokens");
    st.sites = 1;
    // Expect `74 0C C7 47 08 00 00 00 00` (je +0x0C; mov dword ptr [rdi+8], 0)
    static const uint8_t kExpected[9] = { 0x74, 0x0C, 0xC7, 0x47, 0x08, 0x00, 0x00, 0x00, 0x00 };
    if (memcmp(site, kExpected, sizeof(kExpected)) != 0) {
        static const uint8_t kNops[2] = { 0x90, 0x90 };
        if (!WriteCode(site, kNops, sizeof(kNops), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
        st.result = PatchResult::Applied;
        st.at = site;
        return st;
    }
    uint8_t* cave = NearData(48);
    if (!cave) { st.result = PatchResult::ProtectFailed; return st; }
    uint8_t* code = cave + 4;
    uint8_t* busyTarget = site + 2 + static_cast<int8_t>(site[1]);
    const intptr_t dCave = code - (site + 5);
    const intptr_t dBusy = busyTarget - (code + 22);
    const intptr_t dDone = (site + 9) - (code + 34);
    if (dCave < INT32_MIN || dCave > INT32_MAX ||
        dBusy < INT32_MIN || dBusy > INT32_MAX ||
        dDone < INT32_MIN || dDone > INT32_MAX) {
        st.result = PatchResult::ProtectFailed;
        return st;
    }
    uint8_t buf[38]{};
    // [0..3] = uint32_t counter = 0
    uint8_t* c = buf + 4;
    size_t n = 0;
    c[n++] = 0x75; c[n++] = 0x14;                                     // jne done
    c[n++] = 0xFF; c[n++] = 0x05;                                     // inc dword ptr [cave]
    const int32_t rInc = -12; memcpy(c + n, &rInc, 4); n += 4;
    c[n++] = 0x83; c[n++] = 0x3D;                                     // cmp dword ptr [cave], 120
    const int32_t rCmp = -19; memcpy(c + n, &rCmp, 4); n += 4;
    c[n++] = 0x78;
    c[n++] = 0x73; c[n++] = 0x05;                                     // jae done
    c[n++] = 0xE9;                                                    // jmp busyTarget
    const int32_t rBusy = static_cast<int32_t>(dBusy); memcpy(c + n, &rBusy, 4); n += 4;
    // done:
    c[n++] = 0xC7; c[n++] = 0x47; c[n++] = 0x08; c[n++] = 0; c[n++] = 0; c[n++] = 0; c[n++] = 0;
    c[n++] = 0xE9;
    const int32_t rDone = static_cast<int32_t>(dDone); memcpy(c + n, &rDone, 4); n += 4;
    if (!WriteCode(cave, buf, sizeof(buf), st.err)) { st.result = PatchResult::ProtectFailed; return st; }

    uint8_t jmp[9] = { 0xE9, 0, 0, 0, 0, 0x90, 0x90, 0x90, 0x90 };
    const int32_t rCave = static_cast<int32_t>(dCave);
    memcpy(jmp + 1, &rCave, 4);
    if (!WriteCode(site, jmp, sizeof(jmp), st.err)) { st.result = PatchResult::ProtectFailed; return st; }
    st.result = PatchResult::Applied;
    st.at = site;
    return st;
}

static PatchStatus g_isOnlinePatch;
static PatchStatus g_changeServerShardPatch;
static PatchStatus g_playerSessionAcctPatch;
static PatchStatus g_offlineLocalServicesPatch;
static PatchStatus g_handshakePatch;
static PatchStatus g_megamapCasePatch;
static PatchStatus g_bootIntoPUPatch;
static PatchStatus g_offlineDbPatch;
static PatchStatus g_orLoopPatch;
static PatchStatus g_asopPatch;
static PatchStatus g_noImpoundPatch;
static PatchStatus g_missionServicesPatch;
static PatchStatus g_socialGroupPatch;
static PatchStatus g_serviceStreamsPatch;
static PatchStatus g_remoteConsolePatch;
static PatchStatus g_profilerServerPatch;
static PatchStatus g_loginDataSkipPatch;
static PatchStatus g_loginStatusBypassPatch;
static PatchStatus g_seedScenariosPatch;
static PatchStatus g_seedDbVersionPatch;
static PatchStatus g_ocHierarchyPatch;
static PatchStatus g_waitOcHierarchyPatch;
static PatchStatus g_regOcHierarchyPatch;
static PatchStatus g_spawnNodeIdPatch;
static PatchStatus g_waitQueryPlayerPatch;
static PatchStatus g_aiPriorityGuardPatch;
static PatchStatus g_aiPriorityLookupGuardPatch;
static PatchStatus g_resolveSpawnLocFallbackPatch;
static PatchStatus g_solarSystemFallbackPatch;
static PatchStatus g_missionPlayerShardPatch;
static PatchStatus g_createPlayerBubblePatch;
static PatchStatus g_setNodeNullGuardPatch;
static PatchStatus g_waitClientPlayerPatch;
static PatchStatus g_waitClientActorPatch;
static PatchStatus g_waitGameRulesSpawningPatch;
static PatchStatus g_initActionMapClientPatch;
static PatchStatus g_setLocalPlayerIdPatch;
static PatchStatus g_resourceAddRefGuardPatch;
static PatchStatus g_worldBuilderUpdatePatch;
static PatchStatus g_establishContextGeidPatch;
static PatchStatus g_getClientActorPatch;
static PatchStatus g_grantPlayerTokensPatch;

bool ApplyOfflinePatches() {
    const Section text = FindSection(".text"), rdata = FindSection(".rdata");
    if (!text.base || !rdata.base) { g_isOnlinePatch.result = PatchResult::NotFound; return false; }
    g_text = text;
    g_rdata = rdata;
    g_isOnlinePatch = PatchIsOnlineStore();
    if (g_isOnlinePatch.result == PatchResult::Applied) {
        g_changeServerShardPatch = PatchChangeServerShardPersisted();
        g_playerSessionAcctPatch = PatchOfflinePlayerAccount();
        g_offlineLocalServicesPatch = PatchOfflineLocalServices();
        g_handshakePatch = PatchHandshakeGate();
    }
    g_megamapCasePatch = PatchMegamapCase();
    if (g_isOnlinePatch.result != PatchResult::Applied) return false;
    if (BootIntoPURequested())
        g_bootIntoPUPatch = PatchBootIntoPU();
    g_offlineDbPatch = PatchOfflineDbPath();
    g_orLoopPatch = PatchOrLoopBound();
    g_asopPatch = PatchAsopShardGate();
    g_noImpoundPatch = PatchNoRestrictedAreaImpound();
    g_missionServicesPatch = PatchOfflineMissionServices();
    g_socialGroupPatch = PatchSocialGroupQueries();
    g_serviceStreamsPatch = PatchServiceStreams();
    g_remoteConsolePatch = PatchRemoteConsoleLocal();
    g_profilerServerPatch = PatchNoProfilerServer();
    g_loginDataSkipPatch = PatchLoginDataSkip();
    g_loginStatusBypassPatch = PatchLoginStatusBypass();
    // Pure null-pointer crash guards only; speculative IsShardPersisted=1 CET/fake-GEID bypasses disabled:
    g_aiPriorityGuardPatch = PatchAiPriorityNullGuard();
    g_aiPriorityLookupGuardPatch = PatchAiPriorityLookupGuard();
    g_setNodeNullGuardPatch = PatchSetNodeNullGuard();
    g_resourceAddRefGuardPatch = PatchResourceAddRefNullGuard();

    if (OfflineCapReady("offline.get_client_actor_handle")) {
        uint8_t* site = sco::Sig("offline.get_client_actor_handle");
        if (site) g_entitySystemGlobal = reinterpret_cast<uintptr_t>(site + 7 + Rel32(site + 3));
        g_findEntityByNameAddr = reinterpret_cast<uintptr_t>(sco::Sig("spawn.find_entity_by_name"));
    }
    if (OfflineCapReady("offline.init_action_map_client_player")) {
        uint8_t* iam = sco::Sig("offline.init_action_map_client_player");
        if (iam && iam[0x17] == 0x48 && iam[0x18] == 0x8B && iam[0x19] == 0x0D)
            g_pGameGlobal = reinterpret_cast<uintptr_t>(iam + 0x1E + Rel32(iam + 0x1A));
    }
    if (OfflineCapReady("offline.loading_screen_flag"))
        g_loadingScreenFlagGlobal = reinterpret_cast<uintptr_t>(sco::Sig("offline.loading_screen_flag"));
    return true;
}

void LogOfflinePatches() {
    LogOfflinePatch("offline-force (IsOnline = 0)", g_isOnlinePatch, "offline.force_offline");
    LogOfflinePatch("offline shard persistence off (ChangeServer IsShardPersisted = 0)", g_changeServerShardPatch, "offline.change_server_shard_persisted");
    LogOfflinePatch("offline player session account (default_1)", g_playerSessionAcctPatch, "offline.player_session_account");
    LogOfflinePatch("offline entity-graph & variable services (COfflineEntityGraphDatabase)", g_offlineLocalServicesPatch, "offline.local_services");
    LogOfflinePatch("local handshake (accept frontend connection)", g_handshakePatch, "offline.handshake");
    LogOfflinePatch("megamap keeps record-name case", g_megamapCasePatch, "offline.megamap_case");
    if (g_bootIntoPUPatch.result == PatchResult::NotRun)
        Log("[-] boot into PU: off (set SC_OFFLINE_BOOT_MAP=PU to enable)");
    else if (BootIntoAllSystems())
        LogOfflinePatch("boot into PU, every system (frontend request -> PU_All/SC_Default)", g_bootIntoPUPatch, BootCap());
    else
        LogOfflinePatch("boot into PU (frontend request -> PU/SC_Default)", g_bootIntoPUPatch, BootCap());
    LogOfflinePatch("offline player data from %USER%\\default_1.xml", g_offlineDbPatch, "offline.db_path");
    LogOfflinePatch("query OR-loop bound fix", g_orLoopPatch, "offline.or_loop_bound");
    LogOfflinePatch("ASOP / fleet manager allowed on offline shard", g_asopPatch, "offline.asop_shard_gate");
    LogOfflinePatch("landing zones don't destroy spawned ships", g_noImpoundPatch, "offline.no_impound");
    LogOfflinePatch("offline contract broker + mission service (mobiGlas contracts)", g_missionServicesPatch, "offline.mission_services");
    LogOfflinePatch("party/group checks without the social service (ramming, hostility, law)", g_socialGroupPatch, "offline.social_group");
    LogOfflinePatch("no reconnecting service streams (presence, analytics, trace, echo)", g_serviceStreamsPatch, "offline.service_streams");
    LogOfflinePatch("remote console only on this PC (127.0.0.1)", g_remoteConsolePatch, "offline.remote_console");
    LogOfflinePatch("no Optick profiler server (TCP 31318 closed)", g_profilerServerPatch, "offline.profiler_server");
    LogOfflinePatch("skip LoginData.json when offline", g_loginDataSkipPatch, "offline.login_data_skip");
    LogOfflinePatch("skip online login status check when offline", g_loginStatusBypassPatch, "offline.login_status_bypass");
    LogOfflinePatch("skip mission scenario seeding when offline", g_seedScenariosPatch, "offline.seed_mission_scenarios");
    LogOfflinePatch("skip database version seeding when offline", g_seedDbVersionPatch, "offline.seed_database_version");
    LogOfflinePatch("skip OC hierarchy seeding when offline", g_ocHierarchyPatch, "offline.oc_hierarchy_bypass");
    LogOfflinePatch("skip OC hierarchy wait when offline", g_waitOcHierarchyPatch, "offline.wait_oc_hierarchy");
    LogOfflinePatch("skip OC hierarchy registration when offline", g_regOcHierarchyPatch, "offline.register_oc_hierarchy");
    LogOfflinePatch("skip spawn node_id/GEID check when offline", g_spawnNodeIdPatch, "offline.spawn_node_id");
    LogOfflinePatch("skip WaitForQueryPlayerData when offline", g_waitQueryPlayerPatch, "offline.wait_query_player_data");
    LogOfflinePatch("guard null AI component in priority map", g_aiPriorityGuardPatch, "offline.ai_priority_null_guard");
    LogOfflinePatch("guard null AI component in priority lookup", g_aiPriorityLookupGuardPatch, "offline.ai_priority_lookup_guard");
    LogOfflinePatch("fallback spawn position when location id is 0", g_resolveSpawnLocFallbackPatch, "offline.resolve_spawn_location_fallback");
    LogOfflinePatch("fallback solar system id when hierarchy is empty", g_solarSystemFallbackPatch, "offline.solar_system_fallback");
    LogOfflinePatch("skip mission player join/leave shard RPC when offline", g_missionPlayerShardPatch, "offline.mission_player_shard");
    LogOfflinePatch("skip player entity wait in CreatePlayerStreamingBubble", g_createPlayerBubblePatch, "offline.create_player_streaming_bubble");
    LogOfflinePatch("guard null replication node in SetReplicationNode", g_setNodeNullGuardPatch, "offline.set_node_null_guard");
    LogOfflinePatch("skip WaitClientPlayer when offline", g_waitClientPlayerPatch, "offline.wait_client_player");
    LogOfflinePatch("skip WaitClientActor when offline", g_waitClientActorPatch, "offline.wait_client_actor");
    LogOfflinePatch("skip WaitForGameRulesSpawningModule when offline", g_waitGameRulesSpawningPatch, "offline.wait_gamerules_spawning_module");
    LogOfflinePatch("skip InitActionMap.ClientPlayer when offline", g_initActionMapClientPatch, "offline.init_action_map_client_player");
    LogOfflinePatch("seed local player EntityId in SetLocalPlayerId", g_setLocalPlayerIdPatch, "offline.set_local_player_id");
    LogOfflinePatch("guard null resource in AddRef", g_resourceAddRefGuardPatch, "offline.resource_addref_null_guard");
    LogOfflinePatch("skip CWorldBuilder::UpdatePlanet biome lookup when offline", g_worldBuilderUpdatePatch, "offline.worldbuilder_update_planet");
    LogOfflinePatch("seed playerGEID in OnEstablishContext", g_establishContextGeidPatch, "offline.establish_context_geid");
    LogOfflinePatch("fallback client actor EntityId in GetClientActorHandle", g_getClientActorPatch, "offline.get_client_actor_handle");
    LogOfflinePatch("skip GrantPlayerOwnedTokens replication wait", g_grantPlayerTokensPatch, "offline.grant_player_owned_tokens");
}

void TickOfflineSpawnDiag(DWORD now) {
    if (g_spawnDiagDone) return;

    uintptr_t pLoadMgr = (g_loadingScreenFlagGlobal && IsReadablePtr(g_loadingScreenFlagGlobal, 8))
        ? *reinterpret_cast<const uintptr_t*>(g_loadingScreenFlagGlobal) : 0;
    int loadActive = (pLoadMgr && IsReadablePtr(pLoadMgr + 0xb6a, 1))
        ? static_cast<int>(*reinterpret_cast<const uint8_t*>(pLoadMgr + 0xb6a)) : -1;

    static DWORD s_loadSeenMs = 0;
    if (!g_spawnDiagStartMs) {
        if (loadActive == 1) {
            if (!s_loadSeenMs) s_loadSeenMs = now;
            else if (now - s_loadSeenMs >= 40000) g_spawnDiagStartMs = now - 5000; // log snapshot if stuck loading
            return;
        }
        if (s_loadSeenMs && loadActive == 0) {
            g_spawnDiagStartMs = now;
            return;
        }
        return;
    }
    if (now - g_spawnDiagStartMs < 5000) return;
    g_spawnDiagDone = true;

    uintptr_t pGF = (g_entitySystemGlobal && IsReadablePtr(g_entitySystemGlobal - 8, 8))
        ? *reinterpret_cast<const uintptr_t*>(g_entitySystemGlobal - 8) : 0;
    uint64_t localPlayerId = 0, clientActorId = 0;
    uintptr_t clientPlayerPtr = 0, clientActorPtr = 0;
    if (pGF && IsReadablePtr(pGF, 8)) {
        const uintptr_t vt = *reinterpret_cast<const uintptr_t*>(pGF);
        using GetIdFn = void(__fastcall*)(uintptr_t, uint64_t*);
        using GetPtrFn = void(__fastcall*)(uintptr_t, uintptr_t*);
        if (IsReadablePtr(vt + 0x60, 8)) (*reinterpret_cast<GetIdFn const*>(vt + 0x60))(pGF, &localPlayerId);
        if (IsReadablePtr(vt + 0x78, 8)) {
            uintptr_t tmp[16] = {};
            (*reinterpret_cast<GetPtrFn const*>(vt + 0x78))(pGF, tmp);
            clientPlayerPtr = tmp[0] & 0x0000FFFFFFFFFFFFULL;
        }
        if (IsReadablePtr(vt + 0x98, 8)) (*reinterpret_cast<GetIdFn const*>(vt + 0x98))(pGF, &clientActorId);
        if (IsReadablePtr(vt + 0xa0, 8)) {
            uintptr_t tmp[16] = {};
            (*reinterpret_cast<GetPtrFn const*>(vt + 0xa0))(pGF, tmp);
            clientActorPtr = tmp[0] & 0x0000FFFFFFFFFFFFULL;
        }
    }

    uintptr_t pEntSys = (g_entitySystemGlobal && IsReadablePtr(g_entitySystemGlobal, 8))
        ? *reinterpret_cast<const uintptr_t*>(g_entitySystemGlobal) : 0;
    const uint64_t lookupId = clientActorId ? clientActorId : localPlayerId;
    uintptr_t playerEnt = 0, playerByName = 0;
    if (lookupId) {
        char nm[48]{};
        snprintf(nm, sizeof(nm), "Player_%llu", static_cast<unsigned long long>(lookupId));
        playerByName = FindEntByNameDirect(nm);
    }
    double playerPos[3] = {};
    if (pEntSys && IsReadablePtr(pEntSys, 8)) {
        const uintptr_t vt = *reinterpret_cast<const uintptr_t*>(pEntSys);
        using GetEntHandleFn = void(__fastcall*)(uintptr_t, uintptr_t*, uint64_t);
        if (lookupId && IsReadablePtr(vt + 0x128, 8)) {
            uintptr_t tmp[16] = {};
            (*reinterpret_cast<GetEntHandleFn const*>(vt + 0x128))(pEntSys, tmp, lookupId);
            playerEnt = tmp[0] & 0x0000FFFFFFFFFFFFULL;
        }
        const uintptr_t ent = IsReadablePtr(playerEnt, 8) ? playerEnt : playerByName;
        if (ent && IsReadablePtr(ent, 8)) {
            const uintptr_t evt = *reinterpret_cast<const uintptr_t*>(ent);
            if (IsReadablePtr(evt + 0x318, 8)) Vec3Out(ent, 0x318, playerPos);
        }
    }

    uintptr_t pSys = (g_entitySystemGlobal && IsReadablePtr(g_entitySystemGlobal + 0x20, 8))
        ? *reinterpret_cast<const uintptr_t*>(g_entitySystemGlobal + 0x20) : 0;
    double camPos[3] = {};
    if (pSys && IsReadablePtr(pSys, 8)) {
        const uintptr_t vt = *reinterpret_cast<const uintptr_t*>(pSys);
        using GetCamFn = uintptr_t(__fastcall*)(uintptr_t);
        if (IsReadablePtr(vt + 0x3e0, 8)) {
            const uintptr_t cam = (*reinterpret_cast<GetCamFn const*>(vt + 0x3e0))(pSys);
            if (cam && IsReadablePtr(cam + 0x60, 8)) {
                camPos[0] = *reinterpret_cast<const double*>(cam + 0x18);
                camPos[1] = *reinterpret_cast<const double*>(cam + 0x38);
                camPos[2] = *reinterpret_cast<const double*>(cam + 0x58);
            }
        }
    }

    uintptr_t pGame = (g_pGameGlobal && IsReadablePtr(g_pGameGlobal, 8))
        ? *reinterpret_cast<const uintptr_t*>(g_pGameGlobal) : 0;
    uintptr_t pViewSys = (pGame && IsReadablePtr(pGame + 0x5a8, 8))
        ? *reinterpret_cast<const uintptr_t*>(pGame + 0x5a8) : 0;
    uintptr_t activeView = (pViewSys && IsReadablePtr(pViewSys + 0xb8, 8))
        ? *reinterpret_cast<const uintptr_t*>(pViewSys + 0xb8) : 0;
    int viewD0 = (pViewSys && IsReadablePtr(pViewSys + 0xd0, 1))
        ? static_cast<int>(*reinterpret_cast<const uint8_t*>(pViewSys + 0xd0)) : -1;
    int viewD1 = (pViewSys && IsReadablePtr(pViewSys + 0xd1, 1))
        ? static_cast<int>(*reinterpret_cast<const uint8_t*>(pViewSys + 0xd1)) : -1;
    float fade = (pViewSys && IsReadablePtr(pViewSys + 0x130, 4))
        ? *reinterpret_cast<const float*>(pViewSys + 0x130) : -1.0f;

    Log("[diag] loadMgr=0x%llX loadActive=%d pGF=0x%llX localId=%llu cPlayer=0x%llX cActorId=%llu cActor=0x%llX",
        static_cast<unsigned long long>(pLoadMgr), loadActive,
        static_cast<unsigned long long>(pGF), static_cast<unsigned long long>(localPlayerId),
        static_cast<unsigned long long>(clientPlayerPtr), static_cast<unsigned long long>(clientActorId),
        static_cast<unsigned long long>(clientActorPtr));
    Log("[diag] playerEnt=0x%llX byName=0x%llX pos=(%.1f, %.1f, %.1f) camPos=(%.1f, %.1f, %.1f) pVS=0x%llX actView=0x%llX d0=%d d1=%d fade=%.2f",
        static_cast<unsigned long long>(playerEnt), static_cast<unsigned long long>(playerByName),
        playerPos[0], playerPos[1], playerPos[2],
        camPos[0], camPos[1], camPos[2],
        static_cast<unsigned long long>(pViewSys), static_cast<unsigned long long>(activeView), viewD0, viewD1, fade);
}
