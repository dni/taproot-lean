import Taproot.NestedEUF.BridgeFinish

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Single-query and multi-step erasure of the nested reduction handler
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

/-- Single-query erasure: one `redHandler` step under `aomdlHandler C` projects
to one `presampledNestedHandler` step. -/
theorem erased_redHandler_step {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : BridgeInv C qS xs budget st aomdlSt)
    (hbud : ¬ (isSignQuery q = true) ∨ 0 < budget) :
    (fun p => (p.1.1, stateProj xs p.1.2)) <$>
        (simulateQ (aomdlHandler C)
          ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt =
      (presampledNestedHandler C qS xs q.value).run (stateProj xs st) := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | random k =>
    simp [redHandler, presampledNestedHandler, nestedHandler, liftSlot, stateProj,
      simulate_liftRedProb, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_pure, map_bind, Functor.map_map]
    rw [show (liftM (monadLift (OracleSpec.query k)) :
        OracleComp (AomdlFullSpec n E) _) =
        liftComp (monadLift (OracleSpec.query k)) (AomdlFullSpec n E) from rfl,
      Taproot.MuSig2EUF.Reduction.simulate_liftComp_aomdl, Functor.map_map]
  | hagg arity =>
    simp only [redHandler, presampledNestedHandler, nestedHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_bind,
      StateT.run_get, pure_bind, StateT.run_map]
    have h := congrArg (Functor.map (fun p : ZMod n × NState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleHagg C xs qS (((xs.map C.mulG)[0]?).getD 0)
        ((List.range arity).map fun k => (((groups ())[k + 1]?).getD 0).val)
        ((List.range arity).map fun k =>
          AGM.flattenAt (2 * qS + 1) st.reps
            (⟨⟨(Request.hagg arity : Request M), groups⟩, coeffs⟩ :
              Explained (ZMod n) (Request M) (AGM.Group n E)) (k + 1))
        ((((groups ())[0]?).getD 0).val) st)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | hnonInt =>
    simp only [redHandler, presampledNestedHandler, nestedHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_map]
    have h := congrArg (Functor.map (fun p : ZMod n × NState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleHnonInt C xs qS
        ((((groups ())[0]?).getD 0).val)
        ((((groups ())[1]?).getD 0).val)
        ((((groups ())[2]?).getD 0).val) st)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | hnon m =>
    simp only [redHandler, presampledNestedHandler, nestedHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_map]
    have h := congrArg (Functor.map (fun p : ZMod n × NState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleHnon C xs qS
        ((((groups ())[0]?).getD 0).val)
        ((((groups ())[1]?).getD 0).val)
        ((((groups ())[2]?).getD 0).val) m st)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | hsig m =>
    simp only [redHandler, presampledNestedHandler, nestedHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_bind,
      StateT.run_get, pure_bind, StateT.run_map]
    have h := congrArg (Functor.map (fun p : ZMod n × NState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleHsig C xs qS (((xs.map C.mulG)[0]?).getD 0)
        ((((groups ())[0]?).getD 0).val)
        (AGM.flattenAt (2 * qS + 1) st.reps ⟨⟨Request.hsig m, groups⟩, coeffs⟩ 0)
        ((((groups ())[1]?).getD 0).val) m st)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | sign sid =>
    have hbPos : 0 < budget := hbud.resolve_left (by simp [isSignQuery])
    change (fun p => (p.1.1, stateProj xs p.1.2)) <$>
        (simulateQ (aomdlHandler C)
          ((liftRedProb (redOracleSign qS (xs.map C.mulG) sid)).run st)).run aomdlSt =
      (presampledSign C qS xs sid).run (stateProj xs st)
    rw [simulate_liftRedProb, Functor.map_map]
    exact proj_redOracleSign C sid hinv hbPos
  | sign' sid m sizes honestIdxs =>
    simp only [redHandler, presampledNestedHandler, nestedHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_map]
    have h := congrArg (Functor.map (fun p : Option (ZMod n × ZMod n) × NState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleSign' C sid m sizes honestIdxs
        ⟨⟨Request.sign' sid m sizes honestIdxs, groups⟩, coeffs⟩ hinv)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | sign'' sid =>
    simp only [redHandler, presampledNestedHandler, nestedHandler, run_liftSlot,
      bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
    have h := congrArg (Functor.map (fun p : Option (ZMod n) × NState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleSign'' C sid hinv)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, stateProj] at h ⊢
    exact h

end Presampled

end Taproot.NestedEUF.Bridge
