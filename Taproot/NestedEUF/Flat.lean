import Taproot.NestedEUF.Game

/-!
# Λ = 1 collapse of the nested EUF-CMA game onto the flat game

Deterministic projections showing that the nested definitions of `Game.lean` reduce
to the flat MuSig2 EUF-CMA definitions of `Taproot.MuSig2EUF` when the tree has a
single level:

* `nestedWinBool_single`: a one-level forge is accepted exactly when the flat
  `eufWinBool` accepts it (freshness set mapped level-wise).
* `partialSign_nested_eq_flat`: with `bCheck = b`, `cCheck = e * a`, `aProd = a`, the
  nested honest partial signature is the flat one.
* `levelAggs_single`, `signPrimeChainOK_single`: single-level aggregation and chain
  checks.

These validate the nested win predicate and signing equation against the finished
flat proof. They do not yet identify the two *experiments* (that needs an adversary
translation that tracks the honest nonce per session).
-/

namespace Taproot.NestedEUF

open Curve BIP340 DLC MuSig2 MuSig2Security
open Taproot.NestedMuSig2 (NestedSession)

section Collapse

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

theorem levelAggs_single (aggCoef : List E → E → ZMod n) (L : List E) :
    levelAggs aggCoef [L] = (keyAgg aggCoef L).map fun ctx => [ctx.Q] := by
  unfold levelAggs
  cases h : keyAgg aggCoef L <;> simp [h]

omit [AddCommGroup E] in
theorem signPrimeChainOK_single (honestIdxs : List ℕ) (L : List E) (Qs : List E) :
    signPrimeChainOK honestIdxs [L] Qs = true := by
  simp [signPrimeChainOK]

omit [AddCommGroup E] in
theorem decide_mem_last_single (x : E) (L : List E) :
    decide (x ∈ ([L].getLast?).getD []) = decide (x ∈ L) := rfl

/-- A one-level forge is won in the nested game exactly when it is won in the flat game. -/
theorem nestedWinBool_single (challenge : X → X → M → ZMod n)
    (aggCoef : List E → E → ZMod n) (pk1 : E) (Q : List (List E × M))
    (L : List E) (R : E) (m : M) (s : ZMod n) :
    nestedWinBool C challenge aggCoef pk1 (Q.map fun p => ([p.1], p.2))
        ⟨[L], R, m, s⟩ =
      Taproot.MuSig2EUF.eufWinBool C challenge aggCoef pk1 Q ⟨L, R, m, s⟩ := by
  unfold nestedWinBool Taproot.MuSig2EUF.eufWinBool
  simp only [decide_mem_last_single]
  rw [levelAggs_single]
  cases h : keyAgg aggCoef L with
  | none => simp
  | some ctx =>
    have hmem : (([L], m) ∈ Q.map fun p => ([p.1], p.2)) ↔ (L, m) ∈ Q := by
      simp
    by_cases hQ : (L, m) ∈ Q <;> simp [hQ, hmem] <;>
      (rw [Bool.eq_iff_iff]
       simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
       simp only [decide_eq_false_iff_not]
       tauto)

omit [DecidableEq E] [DecidableEq X] in
/-- With `bCheck = b`, `cCheck = e * a`, `aProd = a`, nested partial signing is flat
partial signing. -/
theorem partialSign_nested_eq_flat (aggCoef : List E → E → ZMod n)
    (ctx : KeyAggCtx n E) (pks : List E) (b e : ZMod n) (R : E) (sk k₁ k₂ : ZMod n) :
    NestedMuSig2.partialSign C
        (⟨ctx, b, R, e, e * aggCoef pks (C.mulG sk), aggCoef pks (C.mulG sk)⟩ :
          NestedSession n E) sk k₁ k₂ =
      MuSig2.partialSign C aggCoef ctx pks ⟨b, R, e⟩ ⟨sk, k₁, k₂⟩ := by
  simp only [NestedMuSig2.partialSign, MuSig2.partialSign]

end Collapse

end Taproot.NestedEUF
