-- Copyright (c) The Bitcoin Core developers
-- Distributed under the MIT software license, see the accompanying
-- file COPYING or http://www.opensource.org/licenses/mit-license.php.
import Taproot.NestedEUF.Reduction
import Taproot.NestedEUF.NonDeg
import Taproot.NestedEUF.Flat

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Nested EUF → interactive AOMDL reduction (trace extraction)

Nested analogue of `Taproot.MuSig2EUF.Reduction.run_extract` (ePrint 2026/223, Theorem 2).
An accepted non-`bad` trace of `runCore` lets `postForgeExtract` win the interactive AOMDL
game under `aomdlHandler`.

The general theorems are `run_extract` and `Guards.nondeg_of_win_and_not_bad` for
signing trees of arbitrary depth `Λ ≥ 1`. `run_extract_depth_one` and
`run_extract_depth_le_two` (and the matching nondeg specializations) are convenience
wrappers only.
-/

namespace Taproot.NestedEUF.Reduction

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState interactiveWinsBool AomdlFullSpec aomdlHandler)
open Taproot.MuSig2EUF (HsigDom aggCoefOf)
open Taproot.MuSig2EUF.Extraction (signCoeff forgeRep forge_scalar_eq NonDeg postForgeSolve)
open Taproot.MuSig2EUF.Guards (inTbl lookupTbl)
open Taproot.NestedEUF (isSignQuery levelAggs_single decide_mem_last_single
  RootFresh_of_nestedWinBool)
open Taproot.NestedEUF.Guards

section Extract

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem forall₂_getD_zero {α β : Type} {R : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs)
    (a0 : α) (b0 : β) (hne : as ≠ []) :
    R ((as[0]?).getD a0) ((bs[0]?).getD b0) := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons hxy _ => simpa using hxy

private theorem simulate_liftRedProb' {α : Type}
    (m : StateT (RedState n E X M) ProbComp α)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) ((liftRedProb m).run st)).run aomdlSt =
      (·, aomdlSt) <$> m.run st :=
  Taproot.MuSig2EUF.Reduction.simulate_liftComp_aomdl C (m.run st) aomdlSt

/-- Deterministic extraction on an accepted non-`bad` trace of `runCore` when every signed
tree and the forged tree have one level. -/
theorem run_extract_depth_one {qS : ℕ} {xs : List (ZMod n)}
    (adv : AlgebraicNestedAdversary n E M)
    (hxs : xs.length = 2 * qS + 1)
    (hbud : IsQueryBoundP
      (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0)))
      (fun q => isSignQuery q = true) qS)
    {accepted : Bool} {f : NForge n E M}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (hmem : (((accepted, f), st), aomdlSt) ∈ support
      ((simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩))
    (hacc : accepted = true)
    (hnotBad : st.bad = false)
    (hdepthQ : ∀ p ∈ st.Q, p.1.length = 1)
    (hdepthF : f.levels.length = 1) :
    ∀ p ∈ support
      ((simulateQ (aomdlHandler C) (postForgeExtract C qS accepted f st)).run aomdlSt),
      interactiveWinsBool p.2 p.1 = true := by
  subst hacc
  set Xs := xs.map C.mulG
  set pk1 := (Xs[0]?).getD 0
  have hinitAlg : IsAlgebraic
      (AGM.representedBasis C Xs (RedState.init (n := n) (E := E) (X := X) (M := M) qS).reps)
      (adv.main (AGM.initial C.G pk1)) := by
    cases xs with
    | nil => simp at hxs
    | cons x0 xs' =>
      have hlen' : (x0 :: xs').length = 2 * qS + 1 := hxs
      have hpk1 : pk1 = C.mulG x0 := by simp [pk1, Xs]
      have hbasis := AGM.representedBasis_initial C x0 xs'
      simp only [RedState.init, hlen'] at hbasis ⊢
      rw [hbasis, hpk1]
      exact adv.algebraic (AGM.initial C.G (C.mulG x0))
  unfold runCore at hmem
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨out, stSim⟩, aomdlSim⟩, hsimMem, hfinMem⟩ := hmem
  obtain ⟨⟨bSim, hinvSim⟩, houtValid⟩ := simulate_redHandler_spec C
    (adv.main (AGM.initial C.G pk1)) (redInv_init C qS xs hxs) hinitAlg hbud hsimMem
  rw [simulate_liftRedProb', support_map] at hfinMem
  obtain ⟨⟨⟨accFin, fFin⟩, stFin⟩, hfinProb, hEqFin⟩ := hfinMem
  simp only [Prod.mk.injEq] at hEqFin
  obtain ⟨⟨⟨haccEq, hfEq⟩, hstEq0⟩, haomdlEq⟩ := hEqFin
  subst haccEq hfEq hstEq0 haomdlEq
  unfold redFinishProb at hfinProb
  set fDec := decodeForge out.value
  by_cases hgoodFin : 0 < fDec.levels.length ∧ (∀ L ∈ fDec.levels, L.length < n) ∧
      fDec.R ≠ 0
  · obtain ⟨hpos, hLlt, hR0⟩ := hgoodFin
    have hpreFalse : (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = false := by
      have h₁ := decide_eq_true_iff.mpr hpos
      have h₂ := decide_eq_true_iff.mpr hLlt
      have h₃ := decide_eq_true_iff.mpr hR0
      simp [h₁, h₂, h₃]
    change _ ∈ support (StateT.run (if (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true
        then _ else _) stSim) at hfinProb
    rw [hpreFalse] at hfinProb
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, pure_bind, mem_support_bind_iff] at hfinProb
    set sizes := out.value.data.2.2
    set repR := AGM.flattenAt (2 * qS + 1) stSim.reps out 0
    set rLs := (List.range sizes.length).map fun d =>
      (List.range (sizes[d]?.getD 0)).map fun k =>
        AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k)
    set gs := out.value.groups () with hgs
    have hgroupGetD : ∀ i : ℕ,
        ((gs[i]?).getD (0 : AGM.GroupElem n E)).val =
          ((gs[i]?).getD (⟨0⟩ : AGM.GroupElem n E)).val := by
      intro i
      cases gs[i]? <;> rfl
    have hreps' : ∀ r ∈ stSim.reps, r.betas.length = xs.length := by
      rw [hinvSim.xs_len]; exact hinvSim.reps_len
    have hrepREval : repR.eval C Xs = fDec.R := by
      have hf := AGM.eval_flattenAt C xs stSim.reps hreps' out houtValid 0
      rw [hinvSim.xs_len] at hf
      rw [hgroupGetD] at hf
      simpa [repR, fDec, decodeForge, Xs] using hf
    have hlevLen : fDec.levels.length = sizes.length := by
      simp [fDec, decodeForge, sizes]
    have hLsLen : ∀ d < sizes.length,
        ((fDec.levels[d]?).getD []).length = sizes[d]?.getD 0 := by
      intro d hd
      simp [fDec, decodeForge, sizes, hd]
    have hlt : ∀ d ∈ List.range fDec.levels.length,
        ((fDec.levels[d]?).getD []).length < n := by
      intro d hd
      rw [List.mem_range] at hd
      exact hLlt _ (by simp [List.getElem?_eq_getElem hd])
    have hrLen : ∀ d ∈ List.range fDec.levels.length,
        ∀ k < ((fDec.levels[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length =
            2 * qS + 1 := by
      intro d hd k hk
      rw [List.mem_range, hlevLen] at hd
      have hd' : d < sizes.length := hd
      rw [hLsLen d hd'] at hk
      have hrLd : (rLs[d]?).getD [] =
          (List.range (sizes[d]?.getD 0)).map fun k =>
            AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k) := by
        simp [rLs, hd']
      rw [hrLd]
      simp [hk]
    have hrEval : ∀ d ∈ List.range fDec.levels.length,
        ∀ k < ((fDec.levels[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C Xs =
            (((fDec.levels[d]?).getD [])[k]?).getD 0 := by
      intro d hd k hk
      rw [List.mem_range, hlevLen] at hd
      have hd' : d < sizes.length := hd
      rw [hLsLen d hd'] at hk
      have hf := AGM.eval_flattenAt C xs stSim.reps hreps' out houtValid
        (1 + (sizes.take d).sum + k)
      rw [hinvSim.xs_len] at hf
      rw [hgroupGetD] at hf
      have hrLd : (rLs[d]?).getD [] =
          (List.range (sizes[d]?.getD 0)).map fun k =>
            AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k) := by
        simp [rLs, hd']
      have hk' : k < (List.range (sizes[d]?.getD 0)).length := by
        simpa [List.length_range] using hk
      have hEq : ((rLs[d]?).getD [])[k]?.getD (AlgRep.zero (2 * qS + 1)) =
          AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k) := by
        rw [hrLd, List.getElem?_map]
        have hrk : (List.range (sizes[d]?.getD 0))[k]? = some k := by
          simpa [List.getElem?_range] using List.getElem?_eq_getElem hk'
        simp [hrk, Option.map_some]
      have hLk :
          (((fDec.levels[d]?).getD [])[k]?).getD 0 =
            (gs[1 + (sizes.take d).sum + k]?.getD { val := 0 }).val := by
        simp only [fDec, decodeForge, sizes, hgs]
        have hdng : (List.range sizes.length)[d]? = some d := List.getElem?_range hd'
        have hrk' : (List.range (sizes[d]?.getD 0))[k]? = some k :=
          List.getElem?_range (by simpa [List.length_range] using hk')
        rw [List.getElem?_map, hdng, Option.map_some, Option.getD_some]
        rw [List.getElem?_map, hrk', Option.map_some, Option.getD_some]
      rw [hEq, hf, hLk]
    obtain ⟨⟨Qs, st1⟩, hm1, hfin1⟩ := hfinProb
    obtain ⟨hinv1, hfor1, _, _, _, _, _, _, _, _, hQ1, _⟩ :=
      mapM_ensureKeyList_spec C (fun d => (fDec.levels[d]?).getD [])
        (fun d => (rLs[d]?).getD []) (List.range fDec.levels.length)
        hinvSim hlt hrLen hrEval hm1
    have hQsLen : Qs.length = fDec.levels.length := by
      rw [← hfor1.length_eq, List.length_range]
    obtain ⟨tg0, htg0, htg0L0, htg0Q⟩ :=
      forall₂_getD_zero hfor1 0 0 (by
        simpa [hlevLen] using List.range_ne_nil.mpr (Nat.pos_iff_ne_zero.mp hpos))
    have htg0L : tg0.L = (fDec.levels[0]?).getD [] := by
      have hsizespos : sizes.length ≠ 0 := by
        rw [← hlevLen]
        exact Nat.pos_iff_ne_zero.mp hpos
      have hlenpos : 0 < (List.range fDec.levels.length).length := by
        simpa [List.length_range, hlevLen] using hpos
      simpa [List.getElem_range hlenpos, List.getElem?_eq_getElem hlenpos] using htg0L0
    by_cases hQ0all : ∀ Q ∈ Qs, Q ≠ 0
    · have hQ0 : (Qs[0]?).getD 0 ≠ 0 := by
        rw [List.getElem?_eq_getElem (show 0 < Qs.length by omega)]
        exact hQ0all _ (List.getElem_mem _)
      have hdecQ : decide (∀ Q ∈ Qs, Q ≠ 0) = true := decide_eq_true_iff.mpr hQ0all
      have hifQ : (!decide (∀ Q ∈ Qs, Q ≠ 0)) = false := by simp [hdecQ]
      simp only [hifQ, Bool.false_eq_true, ↓reduceIte] at hfin1
      rw [StateT.run_bind, mem_support_bind_iff] at hfin1
      obtain ⟨⟨eFin, st2⟩, hm2, hfin2⟩ := hfin1
      obtain ⟨hinv2, _, _, ⟨ts0, hts0, hts0Dom, _⟩, htgSub2, _, _, _, _, _, _, hQ2, _, _⟩ :=
        redQueryHsig_spec C hinv1 hR0 hQ0 (by simp [repR]) hrepREval hm2
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hfin2
      obtain ⟨⟨hwinBool, rfl⟩, hstFin⟩ := hfin2
      subst stFin
      obtain ⟨L₀, hlev⟩ := List.length_eq_one_iff.mp hdepthF
      have htg0L' : tg0.L = L₀ := by rw [htg0L, hlev]; rfl
      have hfDec : fDec = ⟨[L₀], fDec.R, fDec.m, fDec.s⟩ := by
        rcases fDec with ⟨levels, R, m, s⟩
        subst hlev
        rfl
      have hwin : nestedWinBool C (challengeFinalRed st2) (aggCoefFinalRed st2) pk1 st2.Q
          ⟨[L₀], fDec.R, fDec.m, fDec.s⟩ = true := by
        rw [hfDec] at hwinBool
        exact hwinBool.symm
      unfold nestedWinBool at hwin
      rw [levelAggs_single] at hwin
      cases hkey : keyAgg (aggCoefFinalRed st2) L₀ with
      | none => simp [hkey] at hwin
      | some ctx =>
        simp only [hkey, Option.map_some, decide_eq_true_iff, Bool.and_eq_true,
          List.getLast?_singleton, List.all_nil, decide_mem_last_single] at hwin
        obtain ⟨⟨_, hnotSignedRoot⟩, hpkInDec, hver⟩ := hwin
        have hnotSigned : ([L₀], fDec.m) ∉ st2.Q := fun hIn =>
          hnotSignedRoot ([L₀], fDec.m) hIn rfl rfl
        have hpkIn : pk1 ∈ L₀ := by
          have h := hpkInDec.1
          simp [List.getLast?_singleton] at h
          exact decide_eq_true_iff.mp h
        have htg0Mem : tg0 ∈ st2.taggs := htgSub2 tg0 htg0
        have hginv := hinv2.guard_inv hnotBad
        unfold postForgeExtract
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hfTg : st2.taggs.find? (fun tg => decide (tg.L = L₀)) with
        | none =>
          exact absurd (decide_eq_true htg0L') (List.find?_eq_none.mp hfTg tg0 htg0Mem)
        | some tgStar =>
          have htgMem := List.mem_of_find?_eq_some hfTg
          have htgL : tgStar.L = L₀ :=
            of_decide_eq_true (List.find?_some
              (p := fun tg : TaggEntry n E => decide (tg.L = L₀)) hfTg)
          obtain ⟨_, _, _, htgQsum, htgQLen, htgQEvalPair⟩ := hinv2.tagg_eval tgStar htgMem
          obtain ⟨_, _, _, htg0Qsum, _, _⟩ := hinv2.tagg_eval tg0 htg0Mem
          have htgQEval : tgStar.repQ.eval C (xs.map C.mulG) = tgStar.Q := htgQEvalPair.1
          have htgQEq : tgStar.Q = (Qs[0]?).getD 0 := by
            calc
              tgStar.Q = (List.map (fun P => (aggCoefOf st2.hagg tgStar.L P).val • P) tgStar.L).sum := htgQsum
              _ = (List.map (fun P => (aggCoefOf st2.hagg tg0.L P).val • P) tg0.L).sum := by
                  rw [htgL, ← htg0L']
              _ = tg0.Q := htg0Qsum.symm
              _ = (Qs[0]?).getD 0 := htg0Q
          have hdomEq0 : ts0.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m) := by
            rw [hts0Dom, htgQEq]
          cases hfTs : st2.tsigs.find?
              (fun ts => decide (ts.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m))) with
          | none =>
            exact absurd (decide_eq_true hdomEq0) (List.find?_eq_none.mp hfTs ts0 hts0)
          | some tsStar =>
            have htsMem := List.mem_of_find?_eq_some hfTs
            have htsDom : tsStar.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m) :=
              of_decide_eq_true
                (List.find?_some
                  (p := fun ts : TsigEntry n E X M =>
                    decide (ts.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m))) hfTs)
            obtain ⟨⟨mTs, htsDomDef⟩, htsR0, _, htsRLen, htsREval, _, htsLk⟩ :=
              hinv2.tsig_eval tsStar htsMem
            have hdomPair : (C.x tsStar.R, C.x tsStar.Q, mTs) =
                (C.x fDec.R, C.x tgStar.Q, fDec.m) := htsDomDef.symm.trans htsDom
            simp only [Prod.mk.injEq] at hdomPair
            obtain ⟨hxR, hxQ, hmEq⟩ := hdomPair
            have hctxQ : ctx.Q = tgStar.Q := by
              have hctx : ctx = ⟨(List.map (fun P => (aggCoefOf st2.hagg L₀ P).val • P) L₀).sum, 1, 0⟩ := by
                unfold keyAgg aggCoefFinalRed at hkey
                dsimp only at hkey
                split_ifs at hkey with hsum0 <;> cases hkey <;> rfl
              rw [hctx, htgQsum, htgL]
            have hverTs : verify C (challengeFinalRed st2) (C.x tgStar.Q) mTs
                (C.x tsStar.R, fDec.s) = true := by
              rw [hxR, hmEq, ← hctxQ]
              exact hver
            have hchalEq : challengeFinalRed st2 (C.x tsStar.R) (C.x tgStar.Q) mTs =
                tsStar.e := by
              unfold challengeFinalRed
              have hdom' : (C.x tsStar.R, C.x tgStar.Q, mTs) = tsStar.dom := by
                rw [htsDomDef, hxQ]
              rw [hdom']
              unfold lookupTbl at htsLk
              cases hf : st2.hsig.find? (fun p => decide (p.1 = tsStar.dom)) with
              | none => simpa [hf] using htsLk
              | some pv => simpa [hf] using htsLk
            have hforgeScalar : (tsigRepF C tsStar tgStar).dlog aomdlSim.xs = fDec.s := by
              rw [hinvSim.aomdl_xs]
              have hf := forge_scalar_eq C htsR0 (htgQEq ▸ hQ0) htsREval htgQEval
                (htsRLen.trans htgQLen.symm) hverTs
              rw [hchalEq] at hf
              exact hf
            have hnd : NonDeg qS (tsigRepF C tsStar tgStar) st2.slots :=
              nondeg_of_win_and_not_bad_depth_one C hginv hdepthQ htsMem htgMem
                (htgQEq ▸ hQ0) hxQ.symm htsDom
                (htgL ▸ hpkIn)
                (htgL ▸ hnotSigned)
            simpa [postForgeExtract, hlev, hfTg, hfTs] using
              Taproot.MuSig2EUF.Extraction.postForgeSolve_wins C qS fDec.s
                (tsigRepF C tsStar tgStar)
              st2.slots aomdlSim
              hinv2.aomdl_aborted
              ((congrArg List.length hinv2.aomdl_xs).trans hinv2.xs_len)
              hinv2.aomdl_count hinv2.aomdl_reps
              (by simp [tsigRepF, htsRLen, htgQLen])
              hforgeScalar hnd
              (fun j hj eq hs => by rw [hinv2.aomdl_xs]; exact hinv2.slots_dlog j hj eq hs)
    · simp only [hQ0all, decide_false, Bool.not_false, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin1
      exact absurd hfin1.1.1 (by simp)
  · have hpreTrue : (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true := by
      by_cases h1 : 0 < fDec.levels.length <;>
        by_cases h2 : ∀ L ∈ fDec.levels, L.length < n <;> simp_all
    change _ ∈ support (StateT.run (if (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true
        then _ else _) stSim) at hfinProb
    rw [hpreTrue] at hfinProb
    simp at hfinProb

/-- Helper: if `levelAggs` succeeds on `Ls` yielding `Qs'`, then `Qs'.length = Ls.length`
and each `Qs'[d]` equals `(keyAgg ... Ls[d]).Q`. -/
private theorem levelAggs_eq_some_iff {coef : List E → E → ZMod n} :
    ∀ {Ls : List (List E)} {Qs' : List E},
      levelAggs coef Ls = some Qs' →
      Qs'.length = Ls.length ∧
        ∀ d (hdL : d < Ls.length) (hdQ : d < Qs'.length),
          ∃ ctx, keyAgg coef Ls[d] = some ctx ∧ ctx.Q = Qs'[d]
  | [], Qs', h => by
      unfold levelAggs at h
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ hd => by simp at hd⟩
  | L :: Ls, Qs', h => by
      unfold levelAggs at h
      rw [List.mapM_cons] at h
      cases hk : keyAgg coef L with
      | none => simp [hk] at h
      | some ctx =>
        rw [hk] at h
        simp only [Option.map_some, Option.bind_some] at h
        cases htl : Ls.mapM (fun L' => (keyAgg coef L').map KeyAggCtx.Q) with
        | none => simp [htl] at h
        | some qs =>
          rw [htl] at h
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          subst h
          have ih := levelAggs_eq_some_iff (coef := coef) (Ls := Ls) (Qs' := qs) htl
          refine ⟨by simp [ih.1], fun d hdL hdQ => ?_⟩
          cases d with
          | zero => exact ⟨ctx, hk, rfl⟩
          | succ d' => exact ih.2 d' (by simpa using hdL) (by simpa using hdQ)

/-- Deterministic extraction on an accepted non-`bad` trace of `runCore` for signing
and forged trees of arbitrary depth `Λ ≥ 1`. Root freshness comes from the win
via `RootFresh_of_nestedWinBool`. -/
theorem run_extract {qS : ℕ} {xs : List (ZMod n)}
    (adv : AlgebraicNestedAdversary n E M)
    (hxs : xs.length = 2 * qS + 1)
    (hbud : IsQueryBoundP
      (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0)))
      (fun q => isSignQuery q = true) qS)
    {accepted : Bool} {f : NForge n E M}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (hmem : (((accepted, f), st), aomdlSt) ∈ support
      ((simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩))
    (hacc : accepted = true)
    (hnotBad : st.bad = false) :
    ∀ p ∈ support
      ((simulateQ (aomdlHandler C) (postForgeExtract C qS accepted f st)).run aomdlSt),
      interactiveWinsBool p.2 p.1 = true := by
  subst hacc
  set Xs := xs.map C.mulG
  set pk1 := (Xs[0]?).getD 0
  have hinitAlg : IsAlgebraic
      (AGM.representedBasis C Xs (RedState.init (n := n) (E := E) (X := X) (M := M) qS).reps)
      (adv.main (AGM.initial C.G pk1)) := by
    cases xs with
    | nil => simp at hxs
    | cons x0 xs' =>
      have hlen' : (x0 :: xs').length = 2 * qS + 1 := hxs
      have hpk1 : pk1 = C.mulG x0 := by simp [pk1, Xs]
      have hbasis := AGM.representedBasis_initial C x0 xs'
      simp only [RedState.init, hlen'] at hbasis ⊢
      rw [hbasis, hpk1]
      exact adv.algebraic (AGM.initial C.G (C.mulG x0))
  unfold runCore at hmem
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨out, stSim⟩, aomdlSim⟩, hsimMem, hfinMem⟩ := hmem
  obtain ⟨⟨bSim, hinvSim⟩, houtValid⟩ := simulate_redHandler_spec C
    (adv.main (AGM.initial C.G pk1)) (redInv_init C qS xs hxs) hinitAlg hbud hsimMem
  rw [simulate_liftRedProb', support_map] at hfinMem
  obtain ⟨⟨⟨accFin, fFin⟩, stFin⟩, hfinProb, hEqFin⟩ := hfinMem
  simp only [Prod.mk.injEq] at hEqFin
  obtain ⟨⟨⟨haccEq, hfEq⟩, hstEq0⟩, haomdlEq⟩ := hEqFin
  subst haccEq hfEq hstEq0 haomdlEq
  unfold redFinishProb at hfinProb
  set fDec := decodeForge out.value
  by_cases hgoodFin : 0 < fDec.levels.length ∧ (∀ L ∈ fDec.levels, L.length < n) ∧
      fDec.R ≠ 0
  · obtain ⟨hpos, hLlt, hR0⟩ := hgoodFin
    have hpreFalse : (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = false := by
      have h₁ := decide_eq_true_iff.mpr hpos
      have h₂ := decide_eq_true_iff.mpr hLlt
      have h₃ := decide_eq_true_iff.mpr hR0
      simp [h₁, h₂, h₃]
    change _ ∈ support (StateT.run (if (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true
        then _ else _) stSim) at hfinProb
    rw [hpreFalse] at hfinProb
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, pure_bind, mem_support_bind_iff] at hfinProb
    set sizes := out.value.data.2.2
    set repR := AGM.flattenAt (2 * qS + 1) stSim.reps out 0
    set rLs := (List.range sizes.length).map fun d =>
      (List.range (sizes[d]?.getD 0)).map fun k =>
        AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k)
    set gs := out.value.groups () with hgs
    have hgroupGetD : ∀ i : ℕ,
        ((gs[i]?).getD (0 : AGM.GroupElem n E)).val =
          ((gs[i]?).getD (⟨0⟩ : AGM.GroupElem n E)).val := by
      intro i
      cases gs[i]? <;> rfl
    have hreps' : ∀ r ∈ stSim.reps, r.betas.length = xs.length := by
      rw [hinvSim.xs_len]; exact hinvSim.reps_len
    have hrepREval : repR.eval C Xs = fDec.R := by
      have hf := AGM.eval_flattenAt C xs stSim.reps hreps' out houtValid 0
      rw [hinvSim.xs_len] at hf
      rw [hgroupGetD] at hf
      simpa [repR, fDec, decodeForge, Xs] using hf
    have hlevLen : fDec.levels.length = sizes.length := by
      simp [fDec, decodeForge, sizes]
    have hLsLen : ∀ d < sizes.length,
        ((fDec.levels[d]?).getD []).length = sizes[d]?.getD 0 := by
      intro d hd
      simp [fDec, decodeForge, sizes, hd]
    have hlt : ∀ d ∈ List.range fDec.levels.length,
        ((fDec.levels[d]?).getD []).length < n := by
      intro d hd
      rw [List.mem_range] at hd
      exact hLlt _ (by simp [List.getElem?_eq_getElem hd])
    have hrLen : ∀ d ∈ List.range fDec.levels.length,
        ∀ k < ((fDec.levels[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length =
            2 * qS + 1 := by
      intro d hd k hk
      rw [List.mem_range, hlevLen] at hd
      have hd' : d < sizes.length := hd
      rw [hLsLen d hd'] at hk
      have hrLd : (rLs[d]?).getD [] =
          (List.range (sizes[d]?.getD 0)).map fun k =>
            AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k) := by
        simp [rLs, hd']
      rw [hrLd]
      simp [hk]
    have hrEval : ∀ d ∈ List.range fDec.levels.length,
        ∀ k < ((fDec.levels[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C Xs =
            (((fDec.levels[d]?).getD [])[k]?).getD 0 := by
      intro d hd k hk
      rw [List.mem_range, hlevLen] at hd
      have hd' : d < sizes.length := hd
      rw [hLsLen d hd'] at hk
      have hf := AGM.eval_flattenAt C xs stSim.reps hreps' out houtValid
        (1 + (sizes.take d).sum + k)
      rw [hinvSim.xs_len] at hf
      rw [hgroupGetD] at hf
      have hrLd : (rLs[d]?).getD [] =
          (List.range (sizes[d]?.getD 0)).map fun k =>
            AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k) := by
        simp [rLs, hd']
      have hk' : k < (List.range (sizes[d]?.getD 0)).length := by
        simpa [List.length_range] using hk
      have hEq : ((rLs[d]?).getD [])[k]?.getD (AlgRep.zero (2 * qS + 1)) =
          AGM.flattenAt (2 * qS + 1) stSim.reps out (1 + (sizes.take d).sum + k) := by
        rw [hrLd, List.getElem?_map]
        have hrk : (List.range (sizes[d]?.getD 0))[k]? = some k := by
          simpa [List.getElem?_range] using List.getElem?_eq_getElem hk'
        simp [hrk, Option.map_some]
      have hLk :
          (((fDec.levels[d]?).getD [])[k]?).getD 0 =
            (gs[1 + (sizes.take d).sum + k]?.getD { val := 0 }).val := by
        simp only [fDec, decodeForge, sizes, hgs]
        have hdng : (List.range sizes.length)[d]? = some d := List.getElem?_range hd'
        have hrk' : (List.range (sizes[d]?.getD 0))[k]? = some k :=
          List.getElem?_range (by simpa [List.length_range] using hk')
        rw [List.getElem?_map, hdng, Option.map_some, Option.getD_some]
        rw [List.getElem?_map, hrk', Option.map_some, Option.getD_some]
      rw [hEq, hf, hLk]
    obtain ⟨⟨Qs, st1⟩, hm1, hfin1⟩ := hfinProb
    obtain ⟨hinv1, hfor1, _, _, _, _, _, _, _, _, hQ1, _⟩ :=
      mapM_ensureKeyList_spec C (fun d => (fDec.levels[d]?).getD [])
        (fun d => (rLs[d]?).getD []) (List.range fDec.levels.length)
        hinvSim hlt hrLen hrEval hm1
    have hQsLen : Qs.length = fDec.levels.length := by
      rw [← hfor1.length_eq, List.length_range]
    obtain ⟨tg0, htg0, htg0L0, htg0Q⟩ :=
      forall₂_getD_zero hfor1 0 0 (by
        simpa [hlevLen] using List.range_ne_nil.mpr (Nat.pos_iff_ne_zero.mp hpos))
    have htg0L : tg0.L = (fDec.levels[0]?).getD [] := by
      have hlenpos : 0 < (List.range fDec.levels.length).length := by
        simpa [List.length_range, hlevLen] using hpos
      simpa [List.getElem_range hlenpos, List.getElem?_eq_getElem hlenpos] using htg0L0
    by_cases hQ0all : ∀ Q ∈ Qs, Q ≠ 0
    · have hQ0 : (Qs[0]?).getD 0 ≠ 0 := by
        rw [List.getElem?_eq_getElem (show 0 < Qs.length by omega)]
        exact hQ0all _ (List.getElem_mem _)
      have hdecQ : decide (∀ Q ∈ Qs, Q ≠ 0) = true := decide_eq_true_iff.mpr hQ0all
      have hifQ : (!decide (∀ Q ∈ Qs, Q ≠ 0)) = false := by simp [hdecQ]
      simp only [hifQ, Bool.false_eq_true, ↓reduceIte] at hfin1
      rw [StateT.run_bind, mem_support_bind_iff] at hfin1
      obtain ⟨⟨eFin, st2⟩, hm2, hfin2⟩ := hfin1
      obtain ⟨hinv2, _, _, ⟨ts0, hts0, hts0Dom, _⟩, htgSub2, _, _, _, _, _, _, hQ2, _, _⟩ :=
        redQueryHsig_spec C hinv1 hR0 hQ0 (by simp [repR]) hrepREval hm2
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hfin2
      obtain ⟨⟨hwinBool, rfl⟩, hstFin⟩ := hfin2
      subst stFin
      have htg0Mem : tg0 ∈ st2.taggs := htgSub2 tg0 htg0
      have hginv := hinv2.guard_inv hnotBad
      have hheadSome : ∃ L₀, fDec.levels.head? = some L₀ ∧ tg0.L = L₀ := by
        cases hlev : fDec.levels with
        | nil => simp [hlev] at hpos
        | cons L₀ rest =>
          exact ⟨L₀, rfl, by simpa [hlev] using htg0L⟩
      obtain ⟨L₀, hheadL0, htg0L'⟩ := hheadSome
      have hwin : nestedWinBool C (challengeFinalRed st2) (aggCoefFinalRed st2) pk1 st2.Q
          fDec = true := hwinBool.symm
      have hkeyAndHonest : ∃ ctx0, keyAgg (aggCoefFinalRed st2) L₀ = some ctx0 ∧
          verify C (challengeFinalRed st2) (C.x ctx0.Q) fDec.m (C.x fDec.R, fDec.s) = true ∧
          hasHonestKey pk1 st2.taggs L₀ = true := by
        have hwin' := hwin
        unfold nestedWinBool at hwin'
        cases hagg : levelAggs (aggCoefFinalRed st2) fDec.levels with
        | none => simp [hagg] at hwin'
        | some aggQs =>
          rw [hagg] at hwin'
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hwin'
          obtain ⟨⟨_, _⟩, ⟨hpkLast, hchainAll⟩, hver⟩ := hwin'
          obtain ⟨haggLen, haggAt⟩ := levelAggs_eq_some_iff hagg
          obtain ⟨ctx0, hkey0, hctx0Q⟩ := haggAt 0 hpos (haggLen ▸ hpos)
          have hL0At : fDec.levels[0] = L₀ := by
            have := hheadL0
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some.injEq] at this
            exact this
          have hkey0' : keyAgg (aggCoefFinalRed st2) L₀ = some ctx0 := hL0At ▸ hkey0
          have hver' : verify C (challengeFinalRed st2) (C.x ctx0.Q) fDec.m
              (C.x fDec.R, fDec.s) = true := by
            have hq0 : aggQs.head? = some ctx0.Q := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (haggLen ▸ hpos), hctx0Q]
            simpa [hq0] using hver
          have hhonestAt : ∀ k, k < fDec.levels.length →
              hasHonestKey pk1 st2.taggs fDec.levels[fDec.levels.length - 1 - k] = true := by
            intro k
            induction k with
            | zero =>
              intro _
              have hlast : fDec.levels.getLast?.getD [] =
                  fDec.levels[fDec.levels.length - 1] := by
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                  Option.getD_some]
              have hpkMem : pk1 ∈ fDec.levels[fDec.levels.length - 1] := by
                rw [← hlast]
                exact hpkLast
              simpa using hasHonestKey_of_mem hpkMem
            | succ k ih =>
              intro hk
              have hprev : hasHonestKey pk1 st2.taggs
                  fDec.levels[fDec.levels.length - 1 - k] = true := ih (by omega)
              set d := fDec.levels.length - 1 - (k + 1)
              have hd1 : d + 1 = fDec.levels.length - 1 - k := by omega
              have hdLt : d < fDec.levels.length := by omega
              have hd1Lt : d + 1 < fDec.levels.length := by omega
              have hrangeLen : (List.range fDec.levels.length).length = fDec.levels.length :=
                List.length_range
              obtain ⟨tg1, htg1, htg1L, htg1Q⟩ :=
                hfor1.get (hrangeLen ▸ hd1Lt) (hQsLen ▸ hd1Lt)
              have htg1Mem : tg1 ∈ st2.taggs := htgSub2 tg1 htg1
              have htg1L' : tg1.L = fDec.levels[d + 1] := by
                simpa [List.getElem_range (hrangeLen ▸ hd1Lt),
                  List.getElem?_eq_getElem hd1Lt] using htg1L
              have htg1Qnz : tg1.Q ≠ 0 := by
                rw [htg1Q]
                exact hQ0all _ (List.getElem_mem (hQsLen ▸ hd1Lt))
              obtain ⟨ctx1, hkey1, hctx1Q⟩ := haggAt (d + 1) hd1Lt (haggLen ▸ hd1Lt)
              obtain ⟨_, _, _, htg1Qsum, _, _⟩ := hinv2.tagg_eval tg1 htg1Mem
              have hagg1Eq : aggQs[d + 1]'(haggLen ▸ hd1Lt) = tg1.Q := by
                rw [← hctx1Q]
                have hctx1 : ctx1 =
                    ⟨(List.map (fun P => (aggCoefOf st2.hagg fDec.levels[d + 1] P).val • P)
                      fDec.levels[d + 1]).sum, 1, 0⟩ := by
                  unfold keyAgg aggCoefFinalRed at hkey1
                  dsimp only at hkey1
                  split_ifs at hkey1 with hsum0 <;> cases hkey1 <;> rfl
                rw [hctx1, htg1Qsum, htg1L']
              have hpairMem : (fDec.levels[d], aggQs[d + 1]'(haggLen ▸ hd1Lt)) ∈
                  fDec.levels.zip aggQs.tail := by
                have hzipLen : (fDec.levels.zip aggQs.tail).length = fDec.levels.length - 1 := by
                  simp [haggLen]
                have hdZip : d < (fDec.levels.zip aggQs.tail).length := by omega
                have hget := List.getElem_mem hdZip
                simpa [List.getElem_zip, List.getElem_tail] using hget
              have hq1InLd : tg1.Q ∈ fDec.levels[d] := by
                rw [← hagg1Eq]
                exact decide_eq_true_iff.mp ((List.all_eq_true.mp hchainAll) _ hpairMem)
              exact hasHonestKey_of_mem_step hginv.tagg_dag hginv.tagg_no_self
                htg1Mem htg1Qnz hq1InLd (by rw [htg1L']; simpa only [hd1] using hprev)
          have hhonest0 : hasHonestKey pk1 st2.taggs L₀ = true := by
            have h0 := hhonestAt (fDec.levels.length - 1) (by omega)
            have hidx0 : fDec.levels.length - 1 - (fDec.levels.length - 1) = 0 := by omega
            simpa only [hidx0, hL0At] using h0
          exact ⟨ctx0, hkey0', hver', hhonest0⟩
      obtain ⟨ctx0, hkey, hver, hhonest⟩ := hkeyAndHonest
      unfold postForgeExtract
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hheadL0]
      cases hfTg : st2.taggs.find? (fun tg => decide (tg.L = L₀)) with
      | none =>
        exact absurd (decide_eq_true htg0L') (List.find?_eq_none.mp hfTg tg0 htg0Mem)
      | some tgStar =>
        have htgMem := List.mem_of_find?_eq_some hfTg
        have htgL : tgStar.L = L₀ :=
          of_decide_eq_true (List.find?_some
            (p := fun tg : TaggEntry n E => decide (tg.L = L₀)) hfTg)
        obtain ⟨_, _, _, htgQsum, htgQLen, htgQEvalPair⟩ := hinv2.tagg_eval tgStar htgMem
        obtain ⟨_, _, _, htg0Qsum, _, _⟩ := hinv2.tagg_eval tg0 htg0Mem
        have htgQEval : tgStar.repQ.eval C (xs.map C.mulG) = tgStar.Q := htgQEvalPair.1
        have htgQEq : tgStar.Q = (Qs[0]?).getD 0 := by
          calc
            tgStar.Q = (List.map (fun P => (aggCoefOf st2.hagg tgStar.L P).val • P) tgStar.L).sum := htgQsum
            _ = (List.map (fun P => (aggCoefOf st2.hagg tg0.L P).val • P) tg0.L).sum := by
                rw [htgL, ← htg0L']
            _ = tg0.Q := htg0Qsum.symm
            _ = (Qs[0]?).getD 0 := htg0Q
        have hdomEq0 : ts0.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m) := by
          rw [hts0Dom, htgQEq]
        cases hfTs : st2.tsigs.find?
            (fun ts => decide (ts.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m))) with
        | none =>
          exact absurd (decide_eq_true hdomEq0) (List.find?_eq_none.mp hfTs ts0 hts0)
        | some tsStar =>
          have htsMem := List.mem_of_find?_eq_some hfTs
          have htsDom : tsStar.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m) :=
            of_decide_eq_true
              (List.find?_some
                (p := fun ts : TsigEntry n E X M =>
                  decide (ts.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m))) hfTs)
          obtain ⟨⟨mTs, htsDomDef⟩, htsR0, _, htsRLen, htsREval, _, htsLk⟩ :=
            hinv2.tsig_eval tsStar htsMem
          have hdomPair : (C.x tsStar.R, C.x tsStar.Q, mTs) =
              (C.x fDec.R, C.x tgStar.Q, fDec.m) := htsDomDef.symm.trans htsDom
          simp only [Prod.mk.injEq] at hdomPair
          obtain ⟨hxR, hxQ, hmEq⟩ := hdomPair
          have hctxQ : ctx0.Q = tgStar.Q := by
            have hctx : ctx0 = ⟨(List.map (fun P => (aggCoefOf st2.hagg L₀ P).val • P) L₀).sum, 1, 0⟩ := by
              unfold keyAgg aggCoefFinalRed at hkey
              dsimp only at hkey
              split_ifs at hkey with hsum0 <;> cases hkey <;> rfl
            rw [hctx, htgQsum, htgL]
          have hverTs : verify C (challengeFinalRed st2) (C.x tgStar.Q) mTs
              (C.x tsStar.R, fDec.s) = true := by
            rw [hxR, hmEq, ← hctxQ]
            exact hver
          have hchalEq : challengeFinalRed st2 (C.x tsStar.R) (C.x tgStar.Q) mTs =
              tsStar.e := by
            unfold challengeFinalRed
            have hdom' : (C.x tsStar.R, C.x tgStar.Q, mTs) = tsStar.dom := by
              rw [htsDomDef, hxQ]
            rw [hdom']
            unfold lookupTbl at htsLk
            cases hf : st2.hsig.find? (fun p => decide (p.1 = tsStar.dom)) with
            | none => simpa [hf] using htsLk
            | some pv => simpa [hf] using htsLk
          have hforgeScalar : (tsigRepF C tsStar tgStar).dlog aomdlSim.xs = fDec.s := by
            rw [hinvSim.aomdl_xs]
            have hf := forge_scalar_eq C htsR0 (htgQEq ▸ hQ0) htsREval htgQEval
              (htsRLen.trans htgQLen.symm) hverTs
            rw [hchalEq] at hf
            exact hf
          have hnotSignedTg : ∀ tree, (tree, fDec.m) ∈ st2.Q → tree.head? ≠ some tgStar.L := by
            intro tree hmemQ
            rw [htgL, ← hheadL0]
            exact RootFresh_of_nestedWinBool C (challengeFinalRed st2)
              (aggCoefFinalRed st2) pk1 st2.Q fDec hwin tree hmemQ
          have hnd : NonDeg qS (tsigRepF C tsStar tgStar) st2.slots :=
            nondeg_of_win_and_not_bad C hginv htsMem htgMem
              (htgQEq ▸ hQ0) hxQ.symm htsDom
              (htgL ▸ hhonest) hnotSignedTg
          simpa [postForgeExtract, hheadL0, hfTg, hfTs] using
            Taproot.MuSig2EUF.Extraction.postForgeSolve_wins C qS fDec.s
              (tsigRepF C tsStar tgStar)
              st2.slots aomdlSim
              hinv2.aomdl_aborted
              ((congrArg List.length hinv2.aomdl_xs).trans hinv2.xs_len)
              hinv2.aomdl_count hinv2.aomdl_reps
              (by simp [tsigRepF, htsRLen, htgQLen])
              hforgeScalar hnd
              (fun j hj eq hs => by rw [hinv2.aomdl_xs]; exact hinv2.slots_dlog j hj eq hs)
    · simp only [hQ0all, decide_false, Bool.not_false, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin1
      exact absurd hfin1.1.1 (by simp)
  · have hpreTrue : (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true := by
      by_cases h1 : 0 < fDec.levels.length <;>
        by_cases h2 : ∀ L ∈ fDec.levels, L.length < n <;> simp_all
    change _ ∈ support (StateT.run (if (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true
        then _ else _) stSim) at hfinProb
    rw [hpreTrue] at hfinProb
    simp at hfinProb

/-- Depth-at-most-two specialization of `run_extract`. -/
theorem run_extract_depth_le_two {qS : ℕ} {xs : List (ZMod n)}
    (adv : AlgebraicNestedAdversary n E M)
    (hxs : xs.length = 2 * qS + 1)
    (hbud : IsQueryBoundP
      (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0)))
      (fun q => isSignQuery q = true) qS)
    {accepted : Bool} {f : NForge n E M}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (hmem : (((accepted, f), st), aomdlSt) ∈ support
      ((simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩))
    (hacc : accepted = true)
    (hnotBad : st.bad = false)
    (_hdepthQ : ∀ p ∈ st.Q, p.1.length = 1 ∨ p.1.length = 2)
    (_hdepthF : f.levels.length = 1 ∨ f.levels.length = 2) :
    ∀ p ∈ support
      ((simulateQ (aomdlHandler C) (postForgeExtract C qS accepted f st)).run aomdlSt),
      interactiveWinsBool p.2 p.1 = true :=
  run_extract C adv hxs hbud hmem hacc hnotBad

end Extract

end Taproot.NestedEUF.Reduction
