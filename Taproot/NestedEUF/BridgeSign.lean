import Taproot.NestedEUF.BridgeStep

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Erasure of the nested Round 2 `Sign'` handler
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

theorem proj_redOracleSign' {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (sid : ℕ) (m : M) (sizes honestIdxs : List ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : BridgeInv C qS xs budget st aomdlSt) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleSign' C qS (xs.map C.mulG) sid m sizes honestIdxs q).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleSign' C sid m sizes honestIdxs (q.value.groups ())).run
          (toNState xs st) := by
  rw [oracleSign'_eq]
  unfold redOracleSign'
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hSfind : ((toNState xs st).S).find? (fun p => decide (p.1 = sid)) =
      (st.S.find? (fun p => decide (p.1 = sid))).map
        (fun p => (p.1, toOpenSession xs p.2)) :=
    find?_map_snd (toOpenSession xs) (fun a => decide (a = sid)) st.S
  rw [hSfind]
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    simp [stateProj]
  | some pairS =>
    rcases pairS with ⟨sidFound, openS⟩
    simp only [Option.map_some]
    have hpos : 0 < xs.length := by have := hinv.xs_len; omega
    have hpk1 : ((xs.map C.mulG)[0]?).getD 0 = C.mulG (toNState xs st).sk1 := by
      simp [toNState, hpos]
    rw [hpk1]
    set gs := q.value.groups () with hgs
    set Ls : List (List E) := (List.range sizes.length).map (levelKeysOf sizes gs) with hLs
    set outs := (List.range sizes.length).map (levelOutOf sizes gs) with houts
    set pk1 := C.mulG (toNState xs st).sk1 with hpk1def
    by_cases hshape : (!signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls) = true
    · simp only [hshape, ↓reduceIte]
      simp [stateProj]
    · simp only [hshape, Bool.false_eq_true, ↓reduceIte]
      have hLsEq : (List.range sizes.length).map (fun d => (Ls[d]?).getD []) = Ls := by
        rw [hLs]
        apply List.map_congr_left
        intro d hd
        simp [List.mem_range.mp hd]
      refine proj_bind xs _ _ _ _ st
        (proj_mapM_ensureKeyList' C xs qS pk1 (fun d => (Ls[d]?).getD []) _
          (List.range sizes.length) Ls hLsEq st) ?_
      intro Qs s1 _
      unfold signTailG
      by_cases hchain :
          (!(decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs)) = true
      · simp only [hchain, ↓reduceIte]
        simp [stateProj]
      · simp only [hchain, Bool.false_eq_true, ↓reduceIte]
        refine proj_bind xs _ _ _ _ s1
          (proj_mapM_redQueryHnonInt C xs qS
            (fun j => (((outs[j + 1]?).getD ⟨0, 0⟩).R1, ((outs[j + 1]?).getD ⟨0, 0⟩).R2,
              (Qs[j + 1]?).getD 0)) (List.range (sizes.length - 1)) s1) ?_
        intro bInts s2 _
        refine proj_bind xs _ _ _ _ s2
          (proj_redQueryHnon C xs qS _ _ _ m s2) ?_
        intro b₀ s3 _
        refine proj_bind xs _ _ _ _ s3
          (proj_redQueryHsig C xs qS pk1 _ _ _ m s3) ?_
        intro c s4 _
        simp [stateProj, toNState, toOpenSession, toPrimedSession,
          filter_map_snd (toOpenSession xs) (fun b => decide (b ≠ sid)) s4.S]
        exact filter_map_snd (toOpenSession xs) (fun b => !decide (b = sid)) s4.S

end Presampled

end Taproot.NestedEUF.Bridge
