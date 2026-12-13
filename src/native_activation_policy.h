#pragma once
// SPDX-License-Identifier: GPL-3.0-only
// Native activation uses sco::game::host::Composition::ProcessRetained:
// modules stay pinned/mapped until process exit, and Prepare/Start attest
// quiescence via platform.gameReadersQuiesced (startup entry gate / main thread).
namespace offline_host {
inline bool NativeActivationAvailable() noexcept { return true; }
}
