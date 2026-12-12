import Taproot.NestedEUF.BridgeSign

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Erasure of the nested final verification step
-/

set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false

namespace Taproot.NestedEUF.Bridge

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec queryCh queryDLog aomdlHandler)
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom OpenSession plainReply aggCoefOf)
open Taproot.MuSig2EUF.Extraction (embedPartialSignRep signCoeff)
open Reduction

section Presampled

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Tail of `finishNested` after the level aggregates `Qs` are known. -/
noncomputable def finishTailG (pk1 : E) (f : NForge n E M) (Qs : List E) :
    StateT (NState n E X M) ProbComp Bool :=
  if !(decide (∀ Q ∈ Qs, Q ≠ 0)) then
    pure false
  else do
    let _ ← queryHsig (X := X) (M := M) (C.x f.R, C.x ((Qs[0]?).getD 0), f.m)
    let st ← get
    pure (nestedWinBool C (challengeFinal st) (aggCoefFinal st) pk1 st.Q f)

/-- `finishNested` with the aggregates `Qs` bound by an explicit monadic step. -/
theorem finishNested_eq (pk1 : E) (f : NForge n E M) :
    finishNested (X := X) (M := M) C pk1 f =
      (if !(decide (0 < f.levels.length) && decide (∀ L ∈ f.levels, L.length < n) &&
          decide (f.R ≠ 0)) then
        pure false
      else do
        let Qs ← (do
          let coefss ← f.levels.mapM fun L =>
            L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
          pure (List.zipWith aggPoint f.levels coefss) :
            StateT (NState n E X M) ProbComp (List E))
        finishTailG C pk1 f Qs) := by
  unfold finishNested finishTailG
  split_ifs
  · rfl
  · simp only [pure_bind, bind_assoc]

/-- `redFinishProb` computing only the acceptance bit. -/
noncomputable def redFinishBool (qS : ℕ) (pk1 : E)
    (out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E)) :
    StateT (RedState n E X M) ProbComp Bool := do
  let f := decodeForge out.value
  if !(decide (0 < f.levels.length) && decide (∀ L ∈ f.levels, L.length < n) &&
      decide (f.R ≠ 0)) then
    pure false
  else do
    let st0 ← get
    let sizes := out.value.data.2.2
    let repR := AGM.flattenAt (2 * qS + 1) st0.reps out 0
    let rLs := (List.range sizes.length).map fun d =>
      (List.range (sizes[d]?.getD 0)).map fun k =>
        AGM.flattenAt (2 * qS + 1) st0.reps out (1 + (sizes.take d).sum + k)
    let Qs ← (List.range f.levels.length).mapM fun d =>
      ensureKeyList (C := C) qS pk1 ((f.levels[d]?).getD []) ((rLs[d]?).getD [])
    if !(decide (∀ Q ∈ Qs, Q ≠ 0)) then
      pure false
    else do
      let _ ← redQueryHsig C qS pk1 f.R repR ((Qs[0]?).getD 0) f.m
      let st ← get
      pure (nestedWinBool C (challengeFinalRed st) (aggCoefFinalRed st) pk1 st.Q f)

theorem redFinishProb_eq (qS : ℕ) (pk1 : E)
    (out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E)) :
    redFinishProb (X := X) C qS pk1 out =
      (fun b => (b, decodeForge out.value)) <$> redFinishBool C qS pk1 out := by
  unfold redFinishProb redFinishBool
  dsimp only
  split_ifs with h1
  · simp
  · simp only [map_bind]
    refine bind_congr fun st0 => ?_
    refine bind_congr fun Qs => ?_
    split_ifs with h2
    · simp
    · simp only [map_bind]
      refine bind_congr fun _ => ?_
      refine bind_congr fun st => ?_
      simp

omit [AddCommGroup E] [DecidableEq E] in
theorem challengeFinalRed_eq (xs : List (ZMod n)) (st : RedState n E X M) :
    challengeFinalRed st = challengeFinal (toNState xs st) := by
  funext r q m
  unfold challengeFinalRed challengeFinal toNState
  dsimp only
  cases st.hsig.find? (fun p => decide (p.1 = (r, q, m))) <;> rfl

theorem proj_redFinishBool (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E))
    (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$> (redFinishBool C qS pk1 out).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (finishNested C pk1 (decodeForge out.value)).run (toNState xs st) := by
  rw [finishNested_eq]
  unfold redFinishBool
  dsimp only
  set f := decodeForge out.value with hf
  by_cases hcond : (!(decide (0 < f.levels.length) && decide (∀ L ∈ f.levels, L.length < n) &&
      decide (f.R ≠ 0))) = true
  · simp only [hcond, ↓reduceIte]
    simp [stateProj]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    have hLsEq : (List.range f.levels.length).map (fun d => (f.levels[d]?).getD []) =
        f.levels := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [List.getElem?_eq_getElem h2]
    refine proj_bind xs _ _ _ _ st
      (proj_mapM_ensureKeyList' C xs qS pk1 (fun d => (f.levels[d]?).getD []) _
        (List.range f.levels.length) f.levels hLsEq st) ?_
    intro Qs s1 _
    unfold finishTailG
    by_cases hq0 : (!(decide (∀ Q ∈ Qs, Q ≠ 0))) = true
    · simp only [hq0, ↓reduceIte]
      simp [stateProj]
    · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
      refine proj_bind xs _ _ _ _ s1 (proj_redQueryHsig C xs qS pk1 _ _ _ _ s1) ?_
      intro _ s2 _
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_pure,
        stateProj]
      rw [challengeFinalRed_eq xs s2]
      rfl

theorem proj_redFinishProb (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E))
    (st : RedState n E X M) :
    (fun p => p.1.1) <$> (redFinishProb C qS pk1 out).run st =
      Prod.fst <$> (finishNested C pk1 (decodeForge out.value)).run (toNState xs st) := by
  rw [redFinishProb_eq, StateT.run_map, Functor.map_map]
  have h := congrArg (Functor.map Prod.fst) (proj_redFinishBool C xs qS pk1 out st)
  simpa only [Functor.map_map] using h

end Presampled

end Taproot.NestedEUF.Bridge
