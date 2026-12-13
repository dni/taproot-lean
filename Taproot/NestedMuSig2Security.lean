import Taproot.NestedMuSig2
import Taproot.MuSig2Security

/-!
# NestedMuSig2 EUF — Phase B stub (gated on flat concurrent EUF)

Phase A correctness / robustness: `NestedMuSig2.lean`.
Flat EUF games / restricted atoms: `MuSig2Security.lean`.

This module starts Phase B **without** claiming paper Thm 1–2:

* Nested forge predicate (BIP340 under root aggregate key);
* depth-1 (`Λ = 1`) bridge: nested root aggregation reuses flat
  `MuSig2Security.forgeValid_of_verify_aggregate` via `NestedMuSig2.verify_aggregate`.

Full Nested EUF under AOMDL stays parked until flat concurrent EUF is stamped
`have` (vault `reports/musig2-euf-lean-brief.md`).
-/

namespace Taproot.NestedMuSig2Security

open Curve BIP340 DLC MuSig2 NestedMuSig2 MuSig2Security

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E] [DecidableEq E] [DecidableEq X]
  (C : Curve n E X)
variable (aggCoef : List E → E → ZMod n)
variable (nonceCoef : E → E → X → M → ZMod n) (challenge : X → X → M → ZMod n)

/-- Nested forge = flat forge under the root key-agg context. -/
abbrev NestedForge (n : ℕ) (X M : Type) := MuSig2Security.Forge n X M

/-- Nested win at the root: BIP340 verify under `x(Q)`. -/
def nestedWin (ctx : KeyAggCtx n E) (signed : List M) (f : NestedForge n X M) : Prop :=
  MuSig2Security.sequentialWin C challenge ctx signed f

/-- **Depth-1 bridge**: nested `verify_aggregate` yields a nested win-shaped
`forgeValid` under the root key (Λ = 1 / flat root participants). -/
theorem nested_depth1_forgeValid_of_aggregate (parts : List (RootPart n E))
    (hP : ∀ x ∈ parts, x.2.1 = C.mulG x.1)
    (tweaks : List (ZMod n × Bool)) {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef (parts.map (·.2.1)) = some ctx₀)
    (h : applyTweaks C ctx₀ tweaks = some ctx) (m : M)
    (hR : MuSig2.aggNonce (parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩)
      (MuSig2.session C nonceCoef challenge ctx
        (parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩) 0 m).b 0 ≠ 0)
    (hpart : ∀ x ∈ parts,
      let pubs := parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩
      let sess := MuSig2.session C nonceCoef challenge ctx pubs 0 m
      MuSig2.partialSigVerify C aggCoef ctx (parts.map (·.2.1)) sess
        ⟨x.2.1, x.2.2.1.R1, x.2.2.1.R2⟩ x.2.2.2 = true) :
    let pubs := parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩
    let sess := MuSig2.session C nonceCoef challenge ctx pubs 0 m
    let sig := MuSig2.partialSigAgg C ctx sess (parts.map (·.2.2.2))
    MuSig2Security.forgeValid C challenge ctx ⟨m, (C.x sig.R, sig.s)⟩ := by
  intro pubs sess sig
  have := NestedMuSig2.verify_aggregate C aggCoef nonceCoef challenge parts hP tweaks h₀ h m hR
    hpart
  simpa [MuSig2Security.forgeValid, pubs, sess, sig] using this

/-- Depth-1 nested win with empty signed set from honest flat root (`verify_honest`). -/
theorem nested_depth1_honest_win (secs : List (SecSigner n)) (tweaks : List (ZMod n × Bool))
    {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef (secs.map fun s => C.mulG s.sk) = some ctx₀)
    (h : applyTweaks C ctx₀ tweaks = some ctx) (m : M)
    (hR : MuSig2.aggNonce (secs.map (SecSigner.pub C))
      (MuSig2.session C nonceCoef challenge ctx (secs.map (SecSigner.pub C)) 0 m).b 0 ≠ 0) :
    let sess := MuSig2.session C nonceCoef challenge ctx (secs.map (SecSigner.pub C)) 0 m
    let psigs := secs.map (MuSig2.partialSign C aggCoef ctx (secs.map fun s => C.mulG s.sk) sess)
    let sig := MuSig2.partialSigAgg C ctx sess psigs
    nestedWin C challenge ctx [] ⟨m, (C.x sig.R, sig.s)⟩ := by
  intro sess psigs sig
  refine ⟨?_, by simp⟩
  simpa [MuSig2Security.forgeValid] using
    NestedMuSig2.verify_honest C aggCoef nonceCoef challenge secs tweaks h₀ h m hR

/-- Gate reminder: Nested Phase B EUF (paper Thm 1–2) requires flat concurrent
MuSig2 EUF under AOMDL first. -/
theorem phaseB_blocked_on_flat_concurrent : True := trivial

end Taproot.NestedMuSig2Security
