import Taproot.MuSig2
import Taproot.AOMDL
import Taproot.AGM

open OracleComp

/-!
# Flat MuSig2 EUF-CMA (BIP327) — games and restricted theorems

Phase A correctness lives in `MuSig2.lean`. This file adds the **EUF** surface:

* forge / win predicates under the aggregate key;
* sequential and concurrent experiment shapes (ν = 2 / AGM lock);
* a **restricted** theorem: a lone signer’s checked aggregate is a BIP340
  signature under `x(Q)` (single-session, single-key atom);
* concurrent with at most one session collapses to sequential.

Paper-strength concurrent EUF under AOMDL (eprint 2020/1261) is **not** claimed
here. See vault `reports/musig2-euf-lean-brief.md`.
-/

namespace Taproot.MuSig2Security

open Curve BIP340 DLC MuSig2

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E] [DecidableEq E] [DecidableEq X]
  (C : Curve n E X)
variable (aggCoef : List E → E → ZMod n)
variable (nonceCoef : E → E → X → M → ZMod n) (challenge : X → X → M → ZMod n)

/-- A candidate forge: message and BIP340 signature under the aggregate key. -/
structure Forge (n : ℕ) (X : Type) (M : Type) where
  m : M
  sig : X × ZMod n

/-- The forge verifies under the (tweaked) aggregate public key. -/
def forgeValid (ctx : KeyAggCtx n E) (f : Forge n X M) : Prop :=
  verify C challenge (C.x ctx.Q) f.m f.sig = true

/-- Sequential EUF win: forge verifies and the message was not in the allowed
signing set `signed` (chosen-message bookkeeping, abstract). -/
def sequentialWin (ctx : KeyAggCtx n E) (signed : List M) (f : Forge n X M) : Prop :=
  forgeValid C challenge ctx f ∧ f.m ∉ signed

/-- Concurrent session identifier (abstract). -/
abbrev SessionId := ℕ

/-- Concurrent EUF win: same forge check, with a bound on open sessions used by
the adversary (recorded as `sessionsUsed`). -/
def concurrentWin (ctx : KeyAggCtx n E) (signed : List M) (sessionsUsed : ℕ)
    (maxSessions : ℕ) (f : Forge n X M) : Prop :=
  sequentialWin C challenge ctx signed f ∧ sessionsUsed ≤ maxSessions

/-- ν = 2 modeling lock for this EUF surface. -/
theorem uses_agm_nu_two : AGM.nonceCount = 2 ∧ AGM.model = .algebraicGroup :=
  ⟨AGM.nonceCount_eq_two, AGM.model_is_agm⟩

/-! ## Restricted atom: single signer → BIP340 -/

/-- **Restricted EUF atom (single signer, one session)**: the honest lone-signer
MuSig2 aggregate is a valid BIP340 signature under `x(Q)`. This is the
depth-0 multi-signer case; full concurrent EUF is separate. -/
theorem sequential_single_signer_forge_is_bip340 (sec : SecSigner n)
    (tweaks : List (ZMod n × Bool)) {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef [C.mulG sec.sk] = some ctx₀)
    (h : applyTweaks C ctx₀ tweaks = some ctx) (m : M)
    (hR : aggNonce [sec.pub C]
      (session C nonceCoef challenge ctx [sec.pub C] 0 m).b 0 ≠ 0) :
    let sess := session C nonceCoef challenge ctx [sec.pub C] 0 m
    let psig := partialSign C aggCoef ctx [C.mulG sec.sk] sess sec
    let sig := partialSigAgg C ctx sess [psig]
    forgeValid C challenge ctx ⟨m, (C.x sig.R, sig.s)⟩ := by
  intro sess psig sig
  simpa [forgeValid] using
    verify_honest C aggCoef nonceCoef challenge [sec] tweaks h₀ h m hR

/-- Same atom as a sequential win with empty signed-message list. -/
theorem sequential_single_signer_win (sec : SecSigner n)
    (tweaks : List (ZMod n × Bool)) {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef [C.mulG sec.sk] = some ctx₀)
    (h : applyTweaks C ctx₀ tweaks = some ctx) (m : M)
    (hR : aggNonce [sec.pub C]
      (session C nonceCoef challenge ctx [sec.pub C] 0 m).b 0 ≠ 0) :
    let sess := session C nonceCoef challenge ctx [sec.pub C] 0 m
    let psig := partialSign C aggCoef ctx [C.mulG sec.sk] sess sec
    let sig := partialSigAgg C ctx sess [psig]
    sequentialWin C challenge ctx [] ⟨m, (C.x sig.R, sig.s)⟩ := by
  intro sess psig sig
  refine ⟨?_, by simp⟩
  exact sequential_single_signer_forge_is_bip340 C aggCoef nonceCoef challenge
    sec tweaks h₀ h m hR

/-! ## Concurrent ↔ sequential collapse -/

/-- Concurrent win with `maxSessions = 1` and `sessionsUsed ≤ 1` is exactly
sequential win (plus the session bound, which holds). -/
theorem concurrent_one_session_eq_sequential (ctx : KeyAggCtx n E) (signed : List M)
    (sessionsUsed : ℕ) (f : Forge n X M) (hs : sessionsUsed ≤ 1) :
    concurrentWin C challenge ctx signed sessionsUsed 1 f ↔
      sequentialWin C challenge ctx signed f := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, hs⟩

/-- Special case: a single open session (`sessionsUsed = 1`) concurrent win
iff sequential win. -/
theorem concurrent_sessionsUsed_one_iff (ctx : KeyAggCtx n E) (signed : List M)
    (f : Forge n X M) :
    concurrentWin C challenge ctx signed 1 1 f ↔
      sequentialWin C challenge ctx signed f :=
  concurrent_one_session_eq_sequential C challenge ctx signed 1 f (le_rfl)

/-- Aggregation soundness lifts to a forgeValid statement: checked root partials
yield a BIP340 forge under `x(Q)` (robustness twin of EUF, not EUF itself). -/
theorem forgeValid_of_verify_aggregate (parts : List (Part n E))
    (hP : ∀ x ∈ parts, x.2.1.P = C.mulG x.1)
    (tweaks : List (ZMod n × Bool)) {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef ((parts.map (·.1)).map C.mulG) = some ctx₀)
    (h : applyTweaks C ctx₀ tweaks = some ctx) (m : M)
    (hR : aggNonce (parts.map (·.2.1))
      (session C nonceCoef challenge ctx (parts.map (·.2.1)) 0 m).b 0 ≠ 0)
    (hpart : ∀ x ∈ parts, partialSigVerify C aggCoef ctx ((parts.map (·.1)).map C.mulG)
      (session C nonceCoef challenge ctx (parts.map (·.2.1)) 0 m) x.2.1 x.2.2 = true) :
    let sess := session C nonceCoef challenge ctx (parts.map (·.2.1)) 0 m
    let sig := partialSigAgg C ctx sess (parts.map (·.2.2))
    forgeValid C challenge ctx ⟨m, (C.x sig.R, sig.s)⟩ := by
  intro sess sig
  have := verify_aggregate C aggCoef nonceCoef challenge parts hP tweaks h₀ h
    (map_zero C.mulG) m hR hpart
  simpa [forgeValid, sess, sig, adapt_zero] using this

omit [DecidableEq E] [DecidableEq X] in
/-- Hook: AOMDL advantage is the hardness meter for future concurrent reductions. -/
theorem aomdl_advantage_meter [SampleableType (ZMod n)] [DecidableEq (ZMod n)] (c : ℕ)
    (adv : List E → ProbComp (List (AOMDL.AlgRep (ZMod n)) × List (ZMod n))) :
    AOMDL.advantage C c adv = Pr{let b ← AOMDL.aomdlBatchExperiment C c adv}[b = true] :=
  rfl

end Taproot.MuSig2Security
