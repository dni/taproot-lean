-- Copyright (c) The Bitcoin Core developers
-- Distributed under the MIT software license, see the accompanying
-- file COPYING or http://www.opensource.org/licenses/mit-license.php.
import Taproot.NestedEUF.SizeInv
import Taproot.NestedEUF.ReductionInv
import Taproot.MuSig2EUF.ProbabilityStep

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

/-!
# Single-step hazard bounds for the nested EUF reduction

Bounds the probability that a single fresh random-oracle assignment in
`redQueryHnonInt`, `redQueryHnon`, `redQueryHsig`, or `ensureKeyList`
transitions `bad` from `false` to `true`, under `RedInv`.
-/

namespace Taproot.NestedEUF.Probability

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec aomdlHandler)
open Taproot.MuSig2EUF (HaggDom HsigDom aggCoefOf)
open Taproot.MuSig2EUF.Extraction (signCoeff signCoeff_sq forgeRep forgeRep_coeff)
open Taproot.MuSig2EUF.Guards (LinForm)
open Taproot.MuSig2EUF.Probability
  (prEvent_bind_le_const prEvent_bind_comm prEvent_bool_or_le prEvent_list_any_le
   prEvent_unif_le_inv prEvent_unif_le_two_inv sampleHaggList replaceVal
   sampleHaggList_bad_le)
open Taproot.NestedEUF.Guards
  (TaggEntry TnonIntEntry TnonEntry TsigEntry checkTagg checkTnonInt
   checkTnon checkTsig)
open Taproot.NestedEUF.Reduction

section StepBounds

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem natCast_count_ne_zero {L : List E} {P : E}
    (hmem : P ∈ L) (hlt : L.length < n) :
    (L.count P : ZMod n) ≠ 0 := by
  have hcPos : 0 < L.count P := List.count_pos_iff.mpr hmem
  have hcLt : L.count P < n := lt_of_le_of_lt List.count_le_length hlt
  intro h0
  exact Nat.not_dvd_of_pos_of_lt hcPos hcLt ((ZMod.natCast_eq_zero_iff _ n).mp h0)

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem signCoeff_ne_zero (b : Bool) : signCoeff (n := n) b ≠ 0 := by
  intro h0
  have hsq := signCoeff_sq (n := n) b
  rw [h0, mul_zero] at hsq
  exact zero_ne_one hsq

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem ratio_pred_le_inv (rep : AlgRep (ZMod n)) (j : ℕ) :
    Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        rep.coeff (2 + 2 * j) - b * rep.coeff (1 + 2 * j) = 0) = true] ≤
      (n : ENNReal)⁻¹ := by
  apply prEvent_unif_le_inv
  intro b1 b2 h1 h2
  rw [decide_eq_true_eq] at h1 h2
  have hdiff : (b2 - b1) * rep.coeff (1 + 2 * j) = 0 := by
    linear_combination h1.2 - h2.2
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right h1.1)).symm

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem ratio_scaled_pred_le_inv (rep : AlgRep (ZMod n)) (j : ℕ)
    (c : ZMod n) (hc : c ≠ 0) :
    Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        rep.coeff (2 + 2 * j) - c * b * rep.coeff (1 + 2 * j) = 0) = true] ≤
      (n : ENNReal)⁻¹ := by
  apply prEvent_unif_le_inv
  intro b1 b2 h1 h2
  rw [decide_eq_true_eq] at h1 h2
  have hdiff : (b2 - b1) * (c * rep.coeff (1 + 2 * j)) = 0 := by
    linear_combination h1.2 - h2.2
  exact (sub_eq_zero.mp
    ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hc h1.1))).symm

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem ratio_scaled_right_pred_le_inv (rep : AlgRep (ZMod n)) (j : ℕ)
    (c : ZMod n) (hc : c ≠ 0) :
    Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        rep.coeff (2 + 2 * j) - b * c * rep.coeff (1 + 2 * j) = 0) = true] ≤
      (n : ENNReal)⁻¹ := by
  apply prEvent_unif_le_inv
  intro b1 b2 h1 h2
  rw [decide_eq_true_eq] at h1 h2
  have hdiff : (b2 - b1) * (c * rep.coeff (1 + 2 * j)) = 0 := by
    linear_combination h1.2 - h2.2
  exact (sub_eq_zero.mp
    ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hc h1.1))).symm

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem any_tnons_ratio_scaled_le (rep : AlgRep (ZMod n)) (j : ℕ)
    (tnons : List (TnonEntry n E M)) (htnNz : ∀ tn ∈ tnons, tn.b ≠ 0) :
    Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnons.any fun tn =>
          decide (rep.coeff (2 + 2 * j) - tn.b * b * rep.coeff (1 + 2 * j) = 0)) = true] ≤
      (tnons.length : ENNReal) * (n : ENNReal)⁻¹ := by
  have hmono : ∀ b : ZMod n,
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnons.any fun tn =>
          decide (rep.coeff (2 + 2 * j) - tn.b * b * rep.coeff (1 + 2 * j) = 0)) = true →
      (tnons.any fun tn =>
        decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
          rep.coeff (2 + 2 * j) - tn.b * b * rep.coeff (1 + 2 * j) = 0)) = true := by
    intro b h
    rw [decide_eq_true_eq] at h
    obtain ⟨hc1, htn⟩ := h
    rw [List.any_eq_true] at htn ⊢
    obtain ⟨tn, hmem, heq⟩ := htn
    exact ⟨tn, hmem, decide_eq_true ⟨hc1, of_decide_eq_true heq⟩⟩
  refine (prEvent_mono _ _ _ hmono).trans ?_
  exact prEvent_list_any_le _ _ _ tnons fun tn htn =>
    ratio_scaled_pred_le_inv rep j tn.b (htnNz tn htn)

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem any_tnonInts_ratio_scaled_le (rep : AlgRep (ZMod n)) (j : ℕ)
    (tnonInts : List (TnonIntEntry n E)) (htiNz : ∀ ti ∈ tnonInts, ti.b ≠ 0) :
    Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnonInts.any fun ti =>
          decide (rep.coeff (2 + 2 * j) - b * ti.b * rep.coeff (1 + 2 * j) = 0)) = true] ≤
      (tnonInts.length : ENNReal) * (n : ENNReal)⁻¹ := by
  have hmono : ∀ b : ZMod n,
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnonInts.any fun ti =>
          decide (rep.coeff (2 + 2 * j) - b * ti.b * rep.coeff (1 + 2 * j) = 0)) = true →
      (tnonInts.any fun ti =>
        decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
          rep.coeff (2 + 2 * j) - b * ti.b * rep.coeff (1 + 2 * j) = 0)) = true := by
    intro b h
    rw [decide_eq_true_eq] at h
    obtain ⟨hc1, hti⟩ := h
    rw [List.any_eq_true] at hti ⊢
    obtain ⟨ti, hmem, heq⟩ := hti
    exact ⟨ti, hmem, decide_eq_true ⟨hc1, of_decide_eq_true heq⟩⟩
  refine (prEvent_mono _ _ _ hmono).trans ?_
  exact prEvent_list_any_le _ _ _ tnonInts fun ti hti =>
    ratio_scaled_right_pred_le_inv rep j ti.b (htiNz ti hti)

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem sublistProd_ne_zero_of_mem {tnonInts : List (TnonIntEntry n E)}
    (htiNz : ∀ ti ∈ tnonInts, ti.b ≠ 0) {S : List (TnonIntEntry n E)}
    (hS : S ∈ tnonInts.sublists) : Guards.sublistProd S ≠ 0 := by
  have hsub := List.mem_sublists.mp hS
  unfold Guards.sublistProd
  exact List.prod_ne_zero (fun hx0 => by
    obtain ⟨ti, hti, hb⟩ := List.mem_map.mp hx0
    exact htiNz ti (hsub.subset hti) hb)

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem any_tnons_sublists_ratio_scaled_le (rep : AlgRep (ZMod n)) (j : ℕ)
    (tnons : List (TnonEntry n E M)) (tnonInts : List (TnonIntEntry n E))
    (htnNz : ∀ tn ∈ tnons, tn.b ≠ 0) (htiNz : ∀ ti ∈ tnonInts, ti.b ≠ 0) :
    Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnons.any fun tn =>
          tnonInts.sublists.any fun S =>
            decide (rep.coeff (2 + 2 * j) -
              (tn.b * (b * Guards.sublistProd S)) * rep.coeff (1 + 2 * j) = 0)) = true] ≤
      (tnons.length : ENNReal) * ((tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹) := by
  have hmono : ∀ b : ZMod n,
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnons.any fun tn =>
          tnonInts.sublists.any fun S =>
            decide (rep.coeff (2 + 2 * j) -
              (tn.b * (b * Guards.sublistProd S)) * rep.coeff (1 + 2 * j) = 0)) = true →
      (tnons.any fun tn =>
        tnonInts.sublists.any fun S =>
          decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
            rep.coeff (2 + 2 * j) -
              (tn.b * (b * Guards.sublistProd S)) * rep.coeff (1 + 2 * j) = 0)) = true := by
    intro b h
    rw [decide_eq_true_eq] at h
    obtain ⟨hc1, htn⟩ := h
    rw [List.any_eq_true] at htn ⊢
    obtain ⟨tn, hmem, hS⟩ := htn
    rw [List.any_eq_true] at hS
    obtain ⟨S, hSmem, heq⟩ := hS
    exact ⟨tn, hmem, List.any_eq_true.mpr ⟨S, hSmem, decide_eq_true ⟨hc1, of_decide_eq_true heq⟩⟩⟩
  refine (prEvent_mono _ _ _ hmono).trans ?_
  refine prEvent_list_any_le _ _ _ tnons fun tn htn => ?_
  refine prEvent_list_any_le _ _ _ tnonInts.sublists fun S hS => ?_
  apply prEvent_unif_le_inv
  intro b1 b2 h1 h2
  rw [decide_eq_true_eq] at h1 h2
  have hdiff : (tn.b * Guards.sublistProd S * rep.coeff (1 + 2 * j)) * (b1 - b2) = 0 := by
    linear_combination h2.2 - h1.2
  have hnz : tn.b * Guards.sublistProd S * rep.coeff (1 + 2 * j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (htnNz tn htn) (sublistProd_ne_zero_of_mem htiNz hS)) h1.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem any_sublists_ratio_scaled_le (rep : AlgRep (ZMod n)) (j : ℕ)
    (tnonInts : List (TnonIntEntry n E)) (htiNz : ∀ ti ∈ tnonInts, ti.b ≠ 0) :
    Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnonInts.sublists.any fun S =>
          decide (rep.coeff (2 + 2 * j) -
            (b * Guards.sublistProd S) * rep.coeff (1 + 2 * j) = 0)) = true] ≤
      (tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹ := by
  have hmono : ∀ b : ZMod n,
      decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
        tnonInts.sublists.any fun S =>
          decide (rep.coeff (2 + 2 * j) -
            (b * Guards.sublistProd S) * rep.coeff (1 + 2 * j) = 0)) = true →
      (tnonInts.sublists.any fun S =>
        decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
          rep.coeff (2 + 2 * j) -
            (b * Guards.sublistProd S) * rep.coeff (1 + 2 * j) = 0)) = true := by
    intro b h
    rw [decide_eq_true_eq] at h
    obtain ⟨hc1, hS⟩ := h
    rw [List.any_eq_true] at hS ⊢
    obtain ⟨S, hSmem, heq⟩ := hS
    exact ⟨S, hSmem, decide_eq_true ⟨hc1, of_decide_eq_true heq⟩⟩
  refine (prEvent_mono _ _ _ hmono).trans ?_
  exact prEvent_list_any_le _ _ _ tnonInts.sublists fun S hS =>
    ratio_scaled_right_pred_le_inv rep j (Guards.sublistProd S) (sublistProd_ne_zero_of_mem htiNz hS)

/-! ## `TnonInt` single-step hazard bound -/

/-- Single-step hazard bound for `redQueryHnonInt`. -/
theorem redQueryHnonInt_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false) :
    Pr{let p ← (redQueryHnonInt C qS R1 R2 Q).run st}[p.2.bad = true] ≤
      ((1 + st.tnonInts.sublists.length * st.tnonInts.sublists.length +
          st.tnons.length * st.tnonInts.sublists.length *
            st.tnons.length * st.tnonInts.sublists.length +
          (st.taggs.length + st.tsigs.length + 4 * st.tsigs.length * st.taggs.length) *
            qS * st.tnons.length * st.tnonInts.sublists.length : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  have hginv := hinv.guard_inv hb
  have htnNz : ∀ tn ∈ st.tnons, tn.b ≠ 0 := hginv.tnon_b_ne_zero
  have htiNz : ∀ ti ∈ st.tnonInts, ti.b ≠ 0 := hginv.tnonInt_b_ne_zero
  unfold redQueryHnonInt
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  cases hfind : st.hnonInt.find? (fun p => decide (p.1 = (R1, R2, C.x Q))) with
  | some pb =>
    simp [hb]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_map, map_pure, pure_bind, StateT.run_pure, bind_pure_comp,
      map_bind, bind_map_left, Functor.map_map, prEvent_map, hb, Bool.false_or]
    unfold checkTnonInt
    refine (prEvent_bool_or_le _ _ _).trans ?_
    refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl) le_rfl).trans ?_
    have hG4 : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (decide (b = 0) ||
          st.tnonInts.sublists.any (fun S1 => st.tnonInts.sublists.any fun S2 =>
            decide (b * Guards.sublistProd S1 = Guards.sublistProd S2)) ||
          st.tnons.any (fun tn1 => st.tnonInts.sublists.any fun S1 =>
            st.tnons.any fun tn2 => st.tnonInts.sublists.any fun S2 =>
              decide (tn1.b * (b * Guards.sublistProd S1) =
                tn2.b * Guards.sublistProd S2))) = true] ≤
        ((1 + st.tnonInts.sublists.length * st.tnonInts.sublists.length +
            st.tnons.length * st.tnonInts.sublists.length *
              st.tnons.length * st.tnonInts.sublists.length : ℕ) : ENNReal) *
          (n : ENNReal)⁻¹ := by
      refine (prEvent_bool_or_le _ _ _).trans ?_
      refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
      have h1 : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[decide (b = 0) = true] ≤
          (n : ENNReal)⁻¹ := by
        apply prEvent_unif_le_inv
        intro b1 b2 ha hb'
        rw [decide_eq_true_eq] at ha hb'
        exact ha.trans hb'.symm
      have h2 : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
          (st.tnonInts.sublists.any fun S1 => st.tnonInts.sublists.any fun S2 =>
            decide (b * Guards.sublistProd S1 = Guards.sublistProd S2)) = true] ≤
          (st.tnonInts.sublists.length : ENNReal) *
            ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹) := by
        refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S1 hS1 => ?_
        refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S2 _ => ?_
        apply prEvent_unif_le_inv
        intro b1 b2 ha hb'
        rw [decide_eq_true_eq] at ha hb'
        have hdiff : (b1 - b2) * Guards.sublistProd S1 = 0 := by linear_combination ha - hb'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
          (sublistProd_ne_zero_of_mem htiNz hS1))
      have h3 : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
          (st.tnons.any fun tn1 => st.tnonInts.sublists.any fun S1 =>
            st.tnons.any fun tn2 => st.tnonInts.sublists.any fun S2 =>
              decide (tn1.b * (b * Guards.sublistProd S1) =
                tn2.b * Guards.sublistProd S2)) = true] ≤
          (st.tnons.length : ENNReal) *
            ((st.tnonInts.sublists.length : ENNReal) *
              ((st.tnons.length : ENNReal) *
                ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))) := by
        refine prEvent_list_any_le _ _ _ st.tnons fun tn1 htn1 => ?_
        refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S1 hS1 => ?_
        refine prEvent_list_any_le _ _ _ st.tnons fun tn2 _ => ?_
        refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S2 _ => ?_
        apply prEvent_unif_le_inv
        intro b1 b2 ha hb'
        rw [decide_eq_true_eq] at ha hb'
        have hdiff : (tn1.b * Guards.sublistProd S1) * (b1 - b2) = 0 := by
          linear_combination ha - hb'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
          (mul_ne_zero (htnNz tn1 htn1) (sublistProd_ne_zero_of_mem htiNz hS1)))
      refine (add_le_add (add_le_add h1 h2) h3).trans ?_
      apply le_of_eq
      push_cast
      ring
    have hG5Q : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.taggs.any fun tg => (List.range qS).any fun j =>
          decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
            st.tnons.any fun tn =>
              st.tnonInts.sublists.any fun S =>
                decide (tg.repQ.coeff (2 + 2 * j) -
                  (tn.b * (b * Guards.sublistProd S)) * tg.repQ.coeff (1 + 2 * j) = 0))) =
          true] ≤
        (st.taggs.length : ENNReal) *
          ((qS : ENNReal) * ((st.tnons.length : ENNReal) *
            ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))) := by
      refine prEvent_list_any_le _ _ _ st.taggs fun tg _ => ?_
      have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
        (fun j b => decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
          st.tnons.any fun tn =>
            st.tnonInts.sublists.any fun S =>
              decide (tg.repQ.coeff (2 + 2 * j) -
                (tn.b * (b * Guards.sublistProd S)) * tg.repQ.coeff (1 + 2 * j) = 0)))
        ((st.tnons.length : ENNReal) * ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))
        (List.range qS)
        (fun j _ => any_tnons_sublists_ratio_scaled_le tg.repQ j st.tnons st.tnonInts htnNz htiNz)
      simpa using hr
    have hG5R : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.tsigs.any fun ts => (List.range qS).any fun j =>
          decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
            st.tnons.any fun tn =>
              st.tnonInts.sublists.any fun S =>
                decide (ts.repR.coeff (2 + 2 * j) -
                  (tn.b * (b * Guards.sublistProd S)) * ts.repR.coeff (1 + 2 * j) = 0))) =
          true] ≤
        (st.tsigs.length : ENNReal) *
          ((qS : ENNReal) * ((st.tnons.length : ENNReal) *
            ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))) := by
      refine prEvent_list_any_le _ _ _ st.tsigs fun ts _ => ?_
      have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
        (fun j b => decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
          st.tnons.any fun tn =>
            st.tnonInts.sublists.any fun S =>
              decide (ts.repR.coeff (2 + 2 * j) -
                (tn.b * (b * Guards.sublistProd S)) * ts.repR.coeff (1 + 2 * j) = 0)))
        ((st.tnons.length : ENNReal) * ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))
        (List.range qS)
        (fun j _ => any_tnons_sublists_ratio_scaled_le ts.repR j st.tnons st.tnonInts htnNz htiNz)
      simpa using hr
    have hG5F : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.tsigs.any fun ts => st.taggs.any fun tg =>
          [false, true].any fun evenR => [false, true].any fun evenQ =>
            let rf := forgeRep ts.repR tg.repQ evenR ts.e (signCoeff evenQ)
            (List.range qS).any fun j =>
              decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
                st.tnons.any fun tn =>
                  st.tnonInts.sublists.any fun S =>
                    decide (rf.coeff (2 + 2 * j) -
                      (tn.b * (b * Guards.sublistProd S)) * rf.coeff (1 + 2 * j) = 0))) =
          true] ≤
        (st.tsigs.length : ENNReal) *
          ((st.taggs.length : ENNReal) *
            (4 * ((qS : ENNReal) * ((st.tnons.length : ENNReal) *
              ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))))) := by
      refine prEvent_list_any_le _ _ _ st.tsigs fun ts _ => ?_
      refine prEvent_list_any_le _ _ _ st.taggs fun tg _ => ?_
      have h2 := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
        (fun evenR b => [false, true].any fun evenQ =>
          let rf := forgeRep ts.repR tg.repQ evenR ts.e (signCoeff evenQ)
          (List.range qS).any fun j =>
            decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
              st.tnons.any fun tn =>
                st.tnonInts.sublists.any fun S =>
                  decide (rf.coeff (2 + 2 * j) -
                    (tn.b * (b * Guards.sublistProd S)) * rf.coeff (1 + 2 * j) = 0)))
        (2 * ((qS : ENNReal) * ((st.tnons.length : ENNReal) *
          ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))))
        [false, true] (fun evenR _ => by
          have h1 := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
            (fun evenQ b =>
              let rf := forgeRep ts.repR tg.repQ evenR ts.e (signCoeff evenQ)
              (List.range qS).any fun j =>
                decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
                  st.tnons.any fun tn =>
                    st.tnonInts.sublists.any fun S =>
                      decide (rf.coeff (2 + 2 * j) -
                        (tn.b * (b * Guards.sublistProd S)) * rf.coeff (1 + 2 * j) = 0)))
            ((qS : ENNReal) * ((st.tnons.length : ENNReal) *
              ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)))
            [false, true] (fun evenQ _ => by
              have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
                (fun j b =>
                  let rf := forgeRep ts.repR tg.repQ evenR ts.e (signCoeff evenQ)
                  decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
                    st.tnons.any fun tn =>
                      st.tnonInts.sublists.any fun S =>
                        decide (rf.coeff (2 + 2 * j) -
                          (tn.b * (b * Guards.sublistProd S)) * rf.coeff (1 + 2 * j) = 0)))
                ((st.tnons.length : ENNReal) *
                  ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))
                (List.range qS)
                (fun j _ => any_tnons_sublists_ratio_scaled_le
                  (forgeRep ts.repR tg.repQ evenR ts.e (signCoeff evenQ)) j
                  st.tnons st.tnonInts htnNz htiNz)
              simpa using hr)
          simpa using h1)
      refine h2.trans (le_of_eq ?_)
      simp only [List.length_cons, List.length_nil, Nat.cast_ofNat]
      ring
    refine (add_le_add (add_le_add (add_le_add hG4 hG5Q) hG5R) hG5F).trans ?_
    apply le_of_eq
    push_cast
    ring

theorem redOracleHnonInt_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false) :
    Pr{let p ← (redOracleHnonInt C qS R1 R2 Q).run st}[p.2.bad = true] ≤
      ((1 + st.tnonInts.sublists.length * st.tnonInts.sublists.length +
          st.tnons.length * st.tnonInts.sublists.length *
            st.tnons.length * st.tnonInts.sublists.length +
          (st.taggs.length + st.tsigs.length + 4 * st.tsigs.length * st.taggs.length) *
            qS * st.tnons.length * st.tnonInts.sublists.length : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  unfold redOracleHnonInt
  by_cases hQ : Q = 0
  · simp [hQ, hb]
  · simp only [hQ, ↓reduceIte]
    exact redQueryHnonInt_bad C R1 R2 Q hinv hb

/-! ## `Tnon` single-step hazard bound -/

/-- Single-step hazard bound for `redQueryHnon`. -/
theorem redQueryHnon_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false) :
    Pr{let p ← (redQueryHnon C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      ((1 + st.tnonInts.sublists.length * st.tnons.length * st.tnonInts.sublists.length +
          (st.taggs.length + 2 * st.tsigs.length) * qS * st.tnonInts.sublists.length : ℕ) :
        ENNReal) *
        (n : ENNReal)⁻¹ := by
  have hginv := hinv.guard_inv hb
  have htiNz : ∀ ti ∈ st.tnonInts, ti.b ≠ 0 := hginv.tnonInt_b_ne_zero
  unfold redQueryHnon
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  cases hfind : st.hnon.find? (fun p => decide (p.1 = (R1, R2, C.x Q, m))) with
  | some pb =>
    simp [hb]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_map, map_pure, pure_bind, StateT.run_pure, bind_pure_comp,
      map_bind, bind_map_left, Functor.map_map, prEvent_map, hb, Bool.false_or]
    unfold checkTnon
    refine (prEvent_bool_or_le _ _ _).trans ?_
    refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl) le_rfl).trans ?_
    have hG4 : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (decide (b = 0) ||
          st.tnonInts.sublists.any (fun S1 => st.tnons.any fun tn2 =>
            st.tnonInts.sublists.any fun S2 =>
              decide (b * Guards.sublistProd S1 = tn2.b * Guards.sublistProd S2))) = true] ≤
        ((1 + st.tnonInts.sublists.length * st.tnons.length *
            st.tnonInts.sublists.length : ℕ) : ENNReal) *
          (n : ENNReal)⁻¹ := by
      refine (prEvent_bool_or_le _ _ _).trans ?_
      have h1 : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[decide (b = 0) = true] ≤
          (n : ENNReal)⁻¹ := by
        apply prEvent_unif_le_inv
        intro b1 b2 ha hb'
        rw [decide_eq_true_eq] at ha hb'
        exact ha.trans hb'.symm
      have h2 : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
          (st.tnonInts.sublists.any fun S1 => st.tnons.any fun tn2 =>
            st.tnonInts.sublists.any fun S2 =>
              decide (b * Guards.sublistProd S1 = tn2.b * Guards.sublistProd S2)) = true] ≤
          (st.tnonInts.sublists.length : ENNReal) *
            ((st.tnons.length : ENNReal) *
              ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)) := by
        refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S1 hS1 => ?_
        refine prEvent_list_any_le _ _ _ st.tnons fun tn2 _ => ?_
        refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S2 _ => ?_
        apply prEvent_unif_le_inv
        intro b1 b2 ha hb'
        rw [decide_eq_true_eq] at ha hb'
        have hdiff : (b1 - b2) * Guards.sublistProd S1 = 0 := by linear_combination ha - hb'
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right
          (sublistProd_ne_zero_of_mem htiNz hS1))
      refine (add_le_add h1 h2).trans ?_
      apply le_of_eq
      push_cast
      ring
    have hG5Q : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.taggs.any fun tg => (List.range qS).any fun j =>
          decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
            st.tnonInts.sublists.any fun S =>
              decide (tg.repQ.coeff (2 + 2 * j) -
                (b * Guards.sublistProd S) * tg.repQ.coeff (1 + 2 * j) = 0))) = true] ≤
        (st.taggs.length : ENNReal) *
          ((qS : ENNReal) * ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)) := by
      refine prEvent_list_any_le _ _ _ st.taggs fun tg _ => ?_
      have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
        (fun j b => decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
          st.tnonInts.sublists.any fun S =>
            decide (tg.repQ.coeff (2 + 2 * j) -
              (b * Guards.sublistProd S) * tg.repQ.coeff (1 + 2 * j) = 0)))
        ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹) (List.range qS)
        (fun j _ => any_sublists_ratio_scaled_le tg.repQ j st.tnonInts htiNz)
      simpa using hr
    have hG5R : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.tsigs.any fun ts => (List.range qS).any fun j =>
          decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
            st.tnonInts.sublists.any fun S =>
              decide (ts.repR.coeff (2 + 2 * j) -
                (b * Guards.sublistProd S) * ts.repR.coeff (1 + 2 * j) = 0))) = true] ≤
        (st.tsigs.length : ENNReal) *
          ((qS : ENNReal) * ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)) := by
      refine prEvent_list_any_le _ _ _ st.tsigs fun ts _ => ?_
      have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
        (fun j b => decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
          st.tnonInts.sublists.any fun S =>
            decide (ts.repR.coeff (2 + 2 * j) -
              (b * Guards.sublistProd S) * ts.repR.coeff (1 + 2 * j) = 0)))
        ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹) (List.range qS)
        (fun j _ => any_sublists_ratio_scaled_le ts.repR j st.tnonInts htiNz)
      simpa using hr
    have hG5F : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.tsigs.any fun ts =>
          match Guards.matchedTaggOf C st.taggs ts.Q with
          | none => false
          | some tg =>
            let rf := tsigRepF C ts tg
            (List.range qS).any fun j =>
              decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
                st.tnonInts.sublists.any fun S =>
                  decide (rf.coeff (2 + 2 * j) -
                    (b * Guards.sublistProd S) * rf.coeff (1 + 2 * j) = 0))) = true] ≤
        (st.tsigs.length : ENNReal) *
          ((qS : ENNReal) * ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)) := by
      refine prEvent_list_any_le _ _ _ st.tsigs fun ts _ => ?_
      cases Guards.matchedTaggOf C st.taggs ts.Q with
      | none => simp
      | some tg =>
        have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun j b => decide ((tsigRepF C ts tg).coeff (1 + 2 * j) ≠ 0 ∧
            st.tnonInts.sublists.any fun S =>
              decide ((tsigRepF C ts tg).coeff (2 + 2 * j) -
                (b * Guards.sublistProd S) * (tsigRepF C ts tg).coeff (1 + 2 * j) = 0)))
          ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹) (List.range qS)
          (fun j _ => any_sublists_ratio_scaled_le (tsigRepF C ts tg) j st.tnonInts htiNz)
        simpa using hr
    refine (add_le_add (add_le_add (add_le_add hG4 hG5Q) hG5R) hG5F).trans ?_
    apply le_of_eq
    push_cast
    ring

theorem redOracleHnon_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false) :
    Pr{let p ← (redOracleHnon C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      ((1 + st.tnonInts.sublists.length * st.tnons.length * st.tnonInts.sublists.length +
          (st.taggs.length + 2 * st.tsigs.length) * qS * st.tnonInts.sublists.length : ℕ) :
        ENNReal) *
        (n : ENNReal)⁻¹ := by
  unfold redOracleHnon
  by_cases hQ : Q = 0
  · simp [hQ, hb]
  · simp only [hQ, ↓reduceIte]
    exact redQueryHnon_bad C R1 R2 Q m hinv hb

/-! ## `Tsig` single-step hazard bound -/

/-- Single-step hazard bound for `redQueryHsig`. -/
theorem redQueryHsig_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false) :
    Pr{let p ← (redQueryHsig C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤
      ((st.linForms.length +
          st.tnons.length * st.tnonInts.sublists.length * qS +
          qS + 1 : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  set dom : HsigDom X M := (C.x R, C.x Q, m)
  have hginv := hinv.guard_inv hb
  unfold redQueryHsig
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  cases hfind : st.hsig.find? (fun p => decide (p.1 = dom)) with
  | some pe =>
    simp [hb]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_map, map_pure, pure_bind, StateT.run_pure, bind_pure_comp,
      map_bind, bind_map_left, Functor.map_map, prEvent_map, hb, Bool.false_or]
    have hbadForms : Pr{let e ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.linForms.any fun F => F.justResolvedZero st.hsig dom e) = true] ≤
        (st.linForms.length : ENNReal) * (n : ENNReal)⁻¹ := by
      refine prEvent_list_any_le _ _ _ st.linForms fun F hF => ?_
      have hwf := (hginv.linForms_ok F hF).1
      apply prEvent_unif_le_inv
      intro e1 e2 h1 h2
      obtain ⟨hcNz, heq1⟩ := LinForm.justResolvedZero_affine hwf h1
      obtain ⟨_, heq2⟩ := LinForm.justResolvedZero_affine hwf h2
      have hdiff : F.coeffOf dom * (e1 - e2) = 0 := by linear_combination heq1 - heq2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcNz)
    unfold checkTsig
    cases hmTg : Guards.matchedTaggOf C st.taggs Q with
    | none =>
      refine hbadForms.trans ?_
      have hle : (st.linForms.length : ENNReal) ≤
          ((st.linForms.length +
            st.tnons.length * st.tnonInts.sublists.length * qS +
            qS + 1 : ℕ) : ENNReal) := by
        exact_mod_cast (by omega : st.linForms.length ≤
          st.linForms.length +
            st.tnons.length * st.tnonInts.sublists.length * qS +
            qS + 1)
      exact mul_le_mul_of_nonneg_right hle zero_le
    | some tg =>
      have htgMem : tg ∈ st.taggs := List.mem_of_find?_eq_some hmTg
      have htgProps := hginv.tagg_props tg htgMem
      have hrepQLen : tg.repQ.betas.length = 2 * qS + 1 := htgProps.1
      have hlenEq : repR.betas.length = tg.repQ.betas.length := hrepRLen.trans hrepQLen.symm
      set eps := signCoeff (n := n) (C.hasEvenY R)
      set gQ := signCoeff (n := n) (C.hasEvenY tg.Q)
      have hgQNz : gQ ≠ 0 := signCoeff_ne_zero (C.hasEvenY tg.Q)
      set formA := Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons repR
      set formB := Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons tg.repQ
      set allTnonsB :=
        st.tnons.flatMap fun tn => st.tnonInts.sublists.map fun S => tn.b * Guards.sublistProd S
      have hallLen : allTnonsB.length = st.tnons.length * st.tnonInts.sublists.length := by
        simp [allTnonsB, List.length_flatMap, List.map_const', List.sum_replicate]
      refine (prEvent_bool_or_le _ _ _).trans ?_
      refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl) le_rfl).trans ?_
      have hG6a : Pr{let e ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
          (allTnonsB.any fun b => (List.range qS).any fun j =>
            let uQ := tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j)
            let rf := forgeRep repR tg.repQ (C.hasEvenY R) e gQ
            decide (uQ ≠ 0 ∧
              rf.coeff (2 + 2 * j) - b * rf.coeff (1 + 2 * j) = 0)) = true] ≤
          (allTnonsB.length : ENNReal) * ((qS : ENNReal) * (n : ENNReal)⁻¹) := by
        refine prEvent_list_any_le _ _ _ allTnonsB fun b _ => ?_
        have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun j e =>
            let uQ := tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j)
            let rf := forgeRep repR tg.repQ (C.hasEvenY R) e gQ
            decide (uQ ≠ 0 ∧ rf.coeff (2 + 2 * j) - b * rf.coeff (1 + 2 * j) = 0))
          (n : ENNReal)⁻¹ (List.range qS) (fun j _ => by
            apply prEvent_unif_le_inv
            intro e1 e2 h1 h2
            rw [decide_eq_true_eq] at h1 h2
            rw [forgeRep_coeff hlenEq, forgeRep_coeff hlenEq] at h1 h2
            have hdiff : (e1 - e2) * (gQ * (tg.repQ.coeff (2 + 2 * j) -
                b * tg.repQ.coeff (1 + 2 * j))) = 0 := by
              linear_combination h1.2 - h2.2
            exact sub_eq_zero.mp
              ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hgQNz h1.1)))
        simpa using hr
      have hG6b : Pr{let e ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
          ((List.range qS).any fun j =>
            decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
              (forgeRep repR tg.repQ (C.hasEvenY R) e gQ).coeff (1 + 2 * j) = 0)) = true] ≤
          (qS : ENNReal) * (n : ENNReal)⁻¹ := by
        have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun j e => decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
            (forgeRep repR tg.repQ (C.hasEvenY R) e gQ).coeff (1 + 2 * j) = 0))
          (n : ENNReal)⁻¹ (List.range qS) (fun j _ => by
            apply prEvent_unif_le_inv
            intro e1 e2 h1 h2
            rw [decide_eq_true_eq] at h1 h2
            rw [forgeRep_coeff hlenEq] at h1 h2
            have hdiff : (e1 - e2) * (gQ * tg.repQ.coeff (1 + 2 * j)) = 0 := by
              linear_combination h1.2 - h2.2
            exact sub_eq_zero.mp
              ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hgQNz h1.1)))
        simpa using hr
      have hG6d : Pr{let e ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
          (if !(Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons tg.L tg.repQ &&
              decide (dom ∉ formA.keys) && decide (dom ∉ formB.keys)) then false
           else
             let formD := LinForm.scaleAdd eps formA (e * gQ) formB
             if formB.isResolved st.hsig then
               formA.isResolved st.hsig && decide (formD.eval st.hsig = 0)
             else
               match formB.terms.find? (fun p => !Taproot.MuSig2EUF.Guards.inTbl st.hsig p.1) with
               | none => false
               | some (d1, wB1) =>
                 decide (eps * formA.coeffOf d1 + (e * gQ) * wB1 = 0)) = true] ≤
          (n : ENNReal)⁻¹ := by
        by_cases hguard : (!(Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons tg.L tg.repQ &&
            decide (dom ∉ formA.keys) && decide (dom ∉ formB.keys))) = true
        · simp only [hguard, ↓reduceIte, Bool.false_eq_true, prEvent_false]
          exact zero_le
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
          have hpkIn : Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons tg.L tg.repQ = true := by
            have hg : (Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons tg.L tg.repQ &&
                decide (dom ∉ formA.keys) && decide (dom ∉ formB.keys)) = true := by
              simpa using hguard
            simp only [Bool.and_eq_true] at hg
            exact hg.1.1
          have hformBMem : formB ∈ st.linForms := htgProps.2 hpkIn
          have hformBOk := hginv.linForms_ok formB hformBMem
          by_cases hresB : formB.isResolved st.hsig = true
          · simp only [hresB, ↓reduceIte]
            have hevalBNz : formB.eval st.hsig ≠ 0 := hformBOk.2 hresB
            apply prEvent_unif_le_inv
            intro e1 e2 h1 h2
            simp only [Bool.and_eq_true, decide_eq_true_eq,
              LinForm.scaleAdd_eval] at h1 h2
            have hdiff : (e1 - e2) * (gQ * formB.eval st.hsig) = 0 := by
              linear_combination h1.2 - h2.2
            exact sub_eq_zero.mp
              ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hgQNz hevalBNz))
          · simp only [hresB, Bool.false_eq_true, ↓reduceIte]
            cases hfTerm : formB.terms.find?
                (fun p => !Taproot.MuSig2EUF.Guards.inTbl st.hsig p.1) with
            | none => simp
            | some dw =>
              rcases dw with ⟨d1, wB1⟩
              have hwNz : wB1 ≠ 0 := hformBOk.1.2 (d1, wB1) (List.mem_of_find?_eq_some hfTerm)
              apply prEvent_unif_le_inv
              intro e1 e2 h1 h2
              rw [decide_eq_true_eq] at h1 h2
              have hdiff : (e1 - e2) * (gQ * wB1) = 0 := by
                linear_combination h1 - h2
              exact sub_eq_zero.mp
                ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hgQNz hwNz))
      refine (add_le_add (add_le_add (add_le_add hbadForms hG6a) hG6b) hG6d).trans ?_
      rw [hallLen]
      apply le_of_eq
      push_cast
      ring

theorem redOracleHsig_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false) :
    Pr{let p ← (redOracleHsig C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤
      ((st.linForms.length +
          st.tnons.length * st.tnonInts.sublists.length * qS +
          qS + 1 : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  unfold redOracleHsig
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp [hRQ, hb]
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte]
    exact redQueryHsig_bad C R repR Q m hinv hrepRLen hb

/-! ## `Tagg` single-step hazard bound -/

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem mapM_redQueryHagg_hagg_eq (L : List E) :
    ∀ (Ps : List E) (st : RedState n E X M),
      (fun p => p.2.hagg) <$>
          (Ps.mapM fun P' => redQueryHagg (n := n) (X := X) (M := M) (L, P')).run st =
        sampleHaggList (n := n) L Ps st.hagg
  | [], st => by simp [sampleHaggList]
  | P :: Ps, st => by
    simp only [List.mapM_cons, StateT.run_bind, map_bind, sampleHaggList]
    rw [redQueryHagg]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    cases hfind : st.hagg.find? (fun p => decide (p.1 = (L, P))) with
    | some pv =>
      simp only [StateT.run_pure, pure_bind]
      simpa [bind_pure_comp] using mapM_redQueryHagg_hagg_eq L Ps st
    | none =>
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, pure_bind, StateT.run_pure, bind_assoc]
      apply bind_congr
      intro v
      simpa [bind_pure_comp] using
        mapM_redQueryHagg_hagg_eq L Ps { st with hagg := ((L, P), v) :: st.hagg }

omit [DecidableEq X] [DecidableEq M] in
private theorem zipWith_sum_mulG_linear (Pstar : E) (dStar : ZMod n)
    (hdStar : Pstar = C.mulG dStar) (baseFn : E → ZMod n) :
    ∀ (Ks : List E),
      (∀ P ∈ Ks, ∃ d : ZMod n, P = C.mulG d) →
      ∃ dRest : ZMod n, ∀ aStar : ZMod n,
        (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) Ks
          (Ks.map fun P => if P = Pstar then aStar else baseFn P)).sum =
          C.mulG (((Ks.count Pstar : ZMod n) * dStar) * aStar + dRest)
  | [], _ => ⟨0, fun aStar => by simp⟩
  | P :: tl, hKs => by
    obtain ⟨dRestTl, htl⟩ := zipWith_sum_mulG_linear Pstar dStar hdStar baseFn tl
      (fun Q hQ => hKs Q (List.mem_cons_of_mem _ hQ))
    by_cases hPP : P = Pstar
    · subst hPP
      refine ⟨dRestTl, fun aStar => ?_⟩
      simp only [List.map_cons, ↓reduceIte, List.zipWith_cons_cons, List.sum_cons,
        List.count_cons_self, Nat.cast_add, Nat.cast_one]
      rw [htl aStar, hdStar, C.val_smul_mulG, ← map_add]
      congr 1
      ring
    · obtain ⟨dP, hdP⟩ := hKs P List.mem_cons_self
      refine ⟨baseFn P * dP + dRestTl, fun aStar => ?_⟩
      have hcEq : (P :: tl).count Pstar = tl.count Pstar :=
        List.count_cons_of_ne hPP
      simp only [List.map_cons, hPP, ↓reduceIte, List.zipWith_cons_cons,
        List.sum_cons, hcEq]
      rw [hdP, C.val_smul_mulG, htl aStar, ← map_add]
      congr 1
      ring

omit [DecidableEq M] in
private theorem x_collision_le_two_inv (mSlope dRest : ZMod n) (hm : mSlope ≠ 0) (xT : X) :
    Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      (decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
        decide (C.x (C.mulG (mSlope * aStar + dRest)) = xT)) = true] ≤
      2 * (n : ENNReal)⁻¹ := by
  apply prEvent_unif_le_two_inv
  intro a0 h0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  refine ⟨(-(mSlope * a0 + dRest) - dRest) / mSlope, fun a ha => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  have hxEq : C.x (C.mulG (mSlope * a + dRest)) =
      C.x (C.mulG (mSlope * a0 + dRest)) := ha.2.trans h0.2.symm
  rcases (AGM.x_eq_iff C ha.1 h0.1).mp hxEq with hpos | hneg
  · left
    have hlin := C.mulG_injective hpos
    have hdiff : mSlope * (a - a0) = 0 := by linear_combination hlin
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hm)
  · right
    rw [← map_neg] at hneg
    have hlin := C.mulG_injective hneg
    have hmul : mSlope * a = -(mSlope * a0 + dRest) - dRest := by
      linear_combination hlin
    rw [← hmul, mul_div_cancel_left₀ _ hm]

omit [DecidableEq X] [DecidableEq M] in
private theorem pt_collision_le_inv (mSlope dRest : ZMod n) (hm : mSlope ≠ 0) (pt : E) :
    Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
      decide (C.mulG (mSlope * aStar + dRest) = pt) = true] ≤
      (n : ENNReal)⁻¹ := by
  apply prEvent_unif_le_inv
  intro a1 a2 h1 h2
  rw [decide_eq_true_eq] at h1 h2
  have hlin := C.mulG_injective (h1.trans h2.symm)
  have hdiff : mSlope * (a1 - a2) = 0 := by linear_combination hlin
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hm)

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem sum_ite_eq_count_mul (pk1 : E) (aStar : ZMod n) :
    ∀ (Ks : List E),
      (Ks.map fun P => if P = pk1 then aStar else (0 : ZMod n)).sum =
        (Ks.count pk1 : ZMod n) * aStar
  | [] => by simp
  | P :: tl => by
    by_cases hP : P = pk1
    · subst hP
      simp only [List.map_cons, ↓reduceIte, List.sum_cons, List.count_cons_self,
        Nat.cast_add, Nat.cast_one, sum_ite_eq_count_mul P aStar tl]
      ring
    · have hcEq : (P :: tl).count pk1 = tl.count pk1 :=
        List.count_cons_of_ne hP
      simp [hP, hcEq, sum_ite_eq_count_mul pk1 aStar tl]

omit [DecidableEq X] [DecidableEq M] in
private theorem repQ_pk1_coords (len : ℕ) (hlenPos : 0 < len) (pk1 : E)
    (taggs : List (TaggEntry n E)) (L : List E) (rL : List (AlgRep (ZMod n)))
    (baseFn : E → ZMod n) (aStar : ZMod n) :
    let fn := fun v (P : E) => if P = pk1 then v else baseFn P
    let keyReps := (List.range L.length).map (canonKeyRep len pk1 taggs L rL)
    let repA := AGM.linComb len (L.map (fn aStar)) keyReps
    let rep0 := AGM.linComb len (L.map (fn 0)) keyReps
    (∀ i, 0 < i → i < len → repA.coeff i = rep0.coeff i) ∧
      repA.coeff 0 = (L.count pk1 : ZMod n) * aStar + rep0.coeff 0 := by
  intro fn keyReps repA rep0
  constructor
  · intro i hiPos hiLt
    dsimp only [repA, rep0, keyReps]
    rw [AGM.linComb_coeff _ _ _ i hiLt, AGM.linComb_coeff _ _ _ i hiLt]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.length_zipWith, List.length_map, List.length_range, min_self] at hk1
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    unfold canonKeyRep
    by_cases hLk : (L[k]?).getD 0 = pk1
    · have hunit0 : (AlgRep.unit (n := n) len 0).coeff i = 0 := by
        unfold AlgRep.coeff AlgRep.unit
        simp [hiLt, Nat.ne_of_gt hiPos]
      simp [hLk, hunit0]
    · have hLkNe : L[k] ≠ pk1 := by simpa [hk1] using hLk
      simp [hLk, fn, hLkNe]
  · dsimp only [repA, rep0, keyReps]
    rw [AGM.linComb_coeff _ _ _ 0 hlenPos, AGM.linComb_coeff _ _ _ 0 hlenPos]
    have hunit00 : (AlgRep.unit (n := n) len 0).coeff 0 = 1 := by
      unfold AlgRep.coeff AlgRep.unit
      simp [hlenPos]
    have hzipEq : ∀ (v : ZMod n),
        List.zipWith (fun a (r : AlgRep (ZMod n)) => a * r.coeff 0) (L.map (fn v))
          ((List.range L.length).map (canonKeyRep len pk1 taggs L rL)) =
        (List.range L.length).map (fun k =>
          if L[k]? = some pk1 then v
          else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff 0) := by
      intro v
      apply List.ext_getElem (by simp)
      intro k hk1 _
      simp only [List.length_zipWith, List.length_map, List.length_range, min_self] at hk1
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getElem?_eq_getElem hk1, Option.getD_some, Option.some.injEq]
      by_cases hLk : L[k] = pk1
      · have hck : canonKeyRep len pk1 taggs L rL k = AlgRep.unit len 0 := by
          unfold canonKeyRep
          simp [hk1, hLk]
        simp [hLk, fn, hck, hunit00]
      · simp [hLk, fn]
    rw [hzipEq aStar, hzipEq 0]
    have hsplit :
        ((List.range L.length).map (fun k =>
          if L[k]? = some pk1 then aStar
          else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff 0)).sum =
        ((List.range L.length).map (fun k =>
          if L[k]? = some pk1 then aStar else 0)).sum +
        ((List.range L.length).map (fun k =>
          if L[k]? = some pk1 then (0 : ZMod n)
          else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff 0)).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro k _
      by_cases hLk : L[k]? = some pk1 <;> simp [hLk]
    have hmapL :
        (List.range L.length).map (fun k => if L[k]? = some pk1 then aStar else 0) =
          L.map (fun P => if P = pk1 then aStar else 0) := by
      apply List.ext_getElem (by simp)
      intro k hk1 _
      simp only [List.length_map, List.length_range] at hk1
      simp [hk1]
    rw [hsplit, hmapL, sum_ite_eq_count_mul pk1 aStar L]

omit [DecidableEq X] [DecidableEq M] in
private theorem repQ_tg1_coords (len : ℕ) (pk1 : E)
    (taggs : List (TaggEntry n E)) (tg1 : TaggEntry n E)
    (htg1Mem : tg1 ∈ taggs) (htg1Q0 : tg1.Q ≠ 0)
    (htaggInj : ∀ t1 ∈ taggs, ∀ t2 ∈ taggs,
      t1.Q ≠ 0 → t2.Q ≠ 0 → C.x t1.Q = C.x t2.Q → t1 = t2)
    (L : List E) (hpkNotMem : pk1 ∉ L) (rL : List (AlgRep (ZMod n)))
    (baseFn : E → ZMod n) (aStar : ZMod n) :
    let fn := fun v (P : E) => if P = tg1.Q then v else baseFn P
    let keyReps := (List.range L.length).map (canonKeyRep len pk1 taggs L rL)
    let repA := AGM.linComb len (L.map (fn aStar)) keyReps
    let rep0 := AGM.linComb len (L.map (fn 0)) keyReps
    ∀ i < len,
      repA.coeff i = ((L.count tg1.Q : ZMod n) * aStar) * tg1.repQ.coeff i + rep0.coeff i := by
  intro fn keyReps repA rep0 i hi
  have hfindTg1 : taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ tg.Q = tg1.Q)) = some tg1 := by
    cases hf : taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ tg.Q = tg1.Q)) with
    | none =>
      exfalso
      exact absurd (decide_eq_true ⟨htg1Q0, rfl⟩) (List.find?_eq_none.mp hf tg1 htg1Mem)
    | some tg' =>
      have hmem' := List.mem_of_find?_eq_some hf
      have hsat := of_decide_eq_true
        (List.find?_some (p := fun (tg : TaggEntry n E) => decide (tg.Q ≠ 0 ∧ tg.Q = tg1.Q)) hf)
      have heq := htaggInj tg' hmem' tg1 htg1Mem hsat.1 htg1Q0 (congrArg C.x hsat.2)
      rw [heq]
  dsimp only [repA, rep0, keyReps]
  rw [AGM.linComb_coeff _ _ _ i hi, AGM.linComb_coeff _ _ _ i hi]
  have hzipEq : ∀ (v : ZMod n),
      List.zipWith (fun a (r : AlgRep (ZMod n)) => a * r.coeff i) (L.map (fn v))
        ((List.range L.length).map (canonKeyRep len pk1 taggs L rL)) =
      (List.range L.length).map (fun k =>
        if L[k]? = some tg1.Q then v * tg1.repQ.coeff i
        else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff i) := by
    intro v
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.length_zipWith, List.length_map, List.length_range, min_self] at hk1
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
      List.getElem?_eq_getElem hk1, Option.getD_some, Option.some.injEq]
    by_cases hLk : L[k] = tg1.Q
    · have hnePk : L[k] ≠ pk1 := fun h => hpkNotMem (h ▸ List.getElem_mem hk1)
      have hck : canonKeyRep len pk1 taggs L rL k = tg1.repQ := by
        unfold canonKeyRep
        rw [List.getElem?_eq_getElem hk1, Option.getD_some, if_neg hnePk, hLk, hfindTg1]
      simp [hLk, fn, hck]
    · simp [hLk, fn]
  rw [hzipEq aStar, hzipEq 0]
  have hsplit :
      ((List.range L.length).map (fun k =>
        if L[k]? = some tg1.Q then aStar * tg1.repQ.coeff i
        else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff i)).sum =
      ((List.range L.length).map (fun k =>
        if L[k]? = some tg1.Q then aStar * tg1.repQ.coeff i else 0)).sum +
      ((List.range L.length).map (fun k =>
        if L[k]? = some tg1.Q then (0 : ZMod n)
        else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff i)).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro k _
    by_cases hLk : L[k]? = some tg1.Q <;> simp [hLk]
  have hmapL :
      (List.range L.length).map (fun k =>
          if L[k]? = some tg1.Q then aStar * tg1.repQ.coeff i else 0) =
        L.map (fun P => if P = tg1.Q then aStar * tg1.repQ.coeff i else 0) := by
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.length_map, List.length_range] at hk1
    simp [hk1]
  rw [hsplit, hmapL, sum_ite_eq_count_mul tg1.Q (aStar * tg1.repQ.coeff i) L]
  have hzero : ((List.range L.length).map (fun k =>
      if L[k]? = some tg1.Q then (0 : ZMod n) * tg1.repQ.coeff i
      else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff i)) =
    ((List.range L.length).map (fun k =>
      if L[k]? = some tg1.Q then (0 : ZMod n)
      else baseFn ((L[k]?).getD 0) * (canonKeyRep len pk1 taggs L rL k).coeff i)) := by
    apply List.map_congr_left
    intro k _
    by_cases hLk : L[k]? = some tg1.Q <;> simp [hLk]
  rw [hzero]
  ring

private theorem rawLinTerms_eval_affine {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)} {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {repA rep1 rep0 : AlgRep (ZMod n)}
    {c : ZMod n} (tbl : List (HsigDom X M × ZMod n))
    (haff : ∀ i < 2 * qS + 1, repA.coeff i = c * rep1.coeff i + rep0.coeff i)
    (hall : Guards.allRatiosMatched qS tnonInts tnons repA = true)
    (hnoZero : ∀ j < qS, rep1.coeff (1 + 2 * j) ≠ 0 → repA.coeff (1 + 2 * j) ≠ 0)
    (hnoRatioProd : ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists, ∀ j < qS,
      rep1.coeff (2 + 2 * j) - (tn.b * Guards.sublistProd S) * rep1.coeff (1 + 2 * j) ≠ 0 →
      repA.coeff (2 + 2 * j) - (tn.b * Guards.sublistProd S) * repA.coeff (1 + 2 * j) ≠ 0) :
    ((Guards.rawLinTerms C pk1 qS taggs tnonInts tnons repA).map
        (fun p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl tbl p.1)).sum =
      c * ((Guards.rawLinTerms C pk1 qS taggs tnonInts tnons rep1).map
          (fun p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl tbl p.1)).sum +
        ((Guards.rawLinTerms C pk1 qS taggs tnonInts tnons rep0).map
          (fun p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl tbl p.1)).sum := by
  have hstep : ∀ (rep : AlgRep (ZMod n)),
      ((Guards.rawLinTerms C pk1 qS taggs tnonInts tnons rep).map
          (fun p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl tbl p.1)).sum =
        ((List.range qS).map fun j =>
          match Guards.rawLinStep C pk1 taggs tnonInts tnons rep j with
          | none => 0
          | some p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl tbl p.1).sum := by
    intro rep
    unfold Guards.rawLinTerms
    generalize List.range qS = js
    induction js with
    | nil => simp
    | cons j js ih =>
      cases h : Guards.rawLinStep C pk1 taggs tnonInts tnons rep j <;> simp [h, ih]
  have hmul : ∀ (l : List ℕ) (f : ℕ → ZMod n),
      c * (l.map f).sum = (l.map (fun j => c * f j)).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons hd tl ih => simp [mul_add, ih]
  rw [hstep repA, hstep rep1, hstep rep0, hmul, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hjlt : j < qS := List.mem_range.mp hj
  have hc1A := haff (1 + 2 * j) (by omega)
  have hc2A := haff (2 + 2 * j) (by omega)
  have hfindMem : ∀ bCand, (Guards.findLinBSlot tnonInts tnons bCand).isSome = true →
      ∃ tn ∈ tnons, ∃ S ∈ tnonInts.sublists, tn.b * Guards.sublistProd S = bCand := by
    intro bCand his
    unfold Guards.findLinBSlot at his
    split at his
    · simp at his
    · rename_i tn hf1
      split at his
      · simp at his
      · rename_i S hf2
        exact ⟨tn, List.mem_of_find?_eq_some hf1, S, List.mem_of_find?_eq_some hf2,
          of_decide_eq_true (List.find?_some (p := fun S' => decide (tn.b * Guards.sublistProd S' = bCand)) hf2)⟩
  have hnoRatio : ∀ bCand, (Guards.findLinBSlot tnonInts tnons bCand).isSome = true →
      repA.coeff (2 + 2 * j) - bCand * repA.coeff (1 + 2 * j) = 0 →
      rep1.coeff (2 + 2 * j) - bCand * rep1.coeff (1 + 2 * j) = 0 := by
    intro bCand his hzeroA
    by_contra hnz1
    obtain ⟨tn, htn, S, hS, rfl⟩ := hfindMem bCand his
    exact hnoRatioProd tn htn S hS j hjlt hnz1 hzeroA
  have hallJ : decide (repA.coeff (1 + 2 * j) = 0) = true ∨
      (Guards.findLinBSlot tnonInts tnons
        (repA.coeff (2 + 2 * j) / repA.coeff (1 + 2 * j))).isSome = true := by
    unfold Guards.allRatiosMatched at hall
    rw [List.all_eq_true] at hall
    simpa [Bool.or_eq_true] using hall j hj
  by_cases hu1 : rep1.coeff (1 + 2 * j) = 0
  · by_cases hu0 : rep0.coeff (1 + 2 * j) = 0
    · have hA0 : repA.coeff (1 + 2 * j) = 0 := by rw [hc1A, hu1, hu0]; ring
      simp [Guards.rawLinStep, hA0, hu1, hu0]
    · have hAeq : repA.coeff (1 + 2 * j) = rep0.coeff (1 + 2 * j) := by
        rw [hc1A, hu1]; ring
      have hAnz : repA.coeff (1 + 2 * j) ≠ 0 := hAeq ▸ hu0
      have his : (Guards.findLinBSlot tnonInts tnons
          (repA.coeff (2 + 2 * j) / repA.coeff (1 + 2 * j))).isSome = true :=
        hallJ.resolve_left (by simp [hAnz])
      set bCand := repA.coeff (2 + 2 * j) / repA.coeff (1 + 2 * j)
      have hzeroA : repA.coeff (2 + 2 * j) - bCand * repA.coeff (1 + 2 * j) = 0 := by
        simp [bCand, div_mul_cancel₀ _ hAnz]
      have hzero1 := hnoRatio bCand his hzeroA
      rw [hu1, mul_zero, sub_zero] at hzero1
      have hA2eq : repA.coeff (2 + 2 * j) = rep0.coeff (2 + 2 * j) := by
        rw [hc2A, hzero1]; ring
      have hstepEq : Guards.rawLinStep C pk1 taggs tnonInts tnons repA j =
          Guards.rawLinStep C pk1 taggs tnonInts tnons rep0 j := by
        unfold Guards.rawLinStep
        simp [hAeq, hA2eq]
      rw [hstepEq]
      simp [Guards.rawLinStep, hu1]
  · have hAnz : repA.coeff (1 + 2 * j) ≠ 0 := hnoZero j hjlt hu1
    have his : (Guards.findLinBSlot tnonInts tnons
        (repA.coeff (2 + 2 * j) / repA.coeff (1 + 2 * j))).isSome = true :=
      hallJ.resolve_left (by simp [hAnz])
    set bCand := repA.coeff (2 + 2 * j) / repA.coeff (1 + 2 * j)
    have hzeroA : repA.coeff (2 + 2 * j) - bCand * repA.coeff (1 + 2 * j) = 0 := by
      simp [bCand, div_mul_cancel₀ _ hAnz]
    have hzero1 := hnoRatio bCand his hzeroA
    have hzero0 : rep0.coeff (2 + 2 * j) - bCand * rep0.coeff (1 + 2 * j) = 0 := by
      linear_combination hzeroA - c * hzero1 - (hc2A - bCand * hc1A)
    have hdiv1 : rep1.coeff (2 + 2 * j) / rep1.coeff (1 + 2 * j) = bCand := by
      rw [div_eq_iff hu1]; exact sub_eq_zero.mp hzero1
    unfold Guards.rawLinStep
    simp only [hAnz, hu1, ↓reduceIte, hdiv1]
    by_cases hu0 : rep0.coeff (1 + 2 * j) = 0
    · simp only [hu0, ↓reduceIte, add_zero]
      cases Guards.findLinBSlot tnonInts tnons (repA.coeff (2 + 2 * j) / repA.coeff (1 + 2 * j)) with
      | none => simp
      | some pair =>
        cases hw : Guards.rawLinHonestWeight C pk1 taggs pair.1 pair.2 with
        | none => simp [hw]
        | some wH =>
          cases hm : Guards.matchedTaggOf C taggs pair.1.Q with
          | none => simp [hw, hm]
          | some tg =>
            simp only [hw, hm, hc1A, hu0, add_zero]
            ring
    · have hdiv0 : rep0.coeff (2 + 2 * j) / rep0.coeff (1 + 2 * j) = bCand := by
        rw [div_eq_iff hu0]; exact sub_eq_zero.mp hzero0
      simp only [hu0, ↓reduceIte, hdiv0]
      cases Guards.findLinBSlot tnonInts tnons (repA.coeff (2 + 2 * j) / repA.coeff (1 + 2 * j)) with
      | none => simp
      | some pair =>
        cases hw : Guards.rawLinHonestWeight C pk1 taggs pair.1 pair.2 with
        | none => simp [hw]
        | some wH =>
          cases hm : Guards.matchedTaggOf C taggs pair.1.Q with
          | none => simp [hw, hm]
          | some tg =>
            simp only [hw, hm, hc1A]
            ring

omit [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem form_eval_singleton_of_mem {D : Type} [DecidableEq D]
    (F : LinForm D n) (hwf : F.Wf) {d1 : D} {w1 : ZMod n}
    (hmem : (d1, w1) ∈ F.terms) :
    (F.terms.map (fun p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl [(d1, (1 : ZMod n))] p.1)).sum =
      w1 := by
  have hnodup : (F.terms.map Prod.fst).Nodup := hwf.1
  generalize F.terms = ts at hmem hnodup
  induction ts with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [List.map_cons, List.sum_cons]
      have hhd : w1 * Taproot.MuSig2EUF.Guards.lookupTbl [(d1, (1 : ZMod n))] d1 = w1 := by
        simp [Taproot.MuSig2EUF.Guards.lookupTbl, List.find?_cons]
      have hrest : (tl.map (fun p =>
          p.2 * Taproot.MuSig2EUF.Guards.lookupTbl [(d1, (1 : ZMod n))] p.1)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        have hne : p.1 ≠ d1 := fun h => hnodup.1 (List.mem_map.mpr ⟨p, hp, h⟩)
        simp [Taproot.MuSig2EUF.Guards.lookupTbl, List.find?_cons, hne.symm]
      rw [hhd, hrest, add_zero]
    · have hne : hd.1 ≠ d1 := fun h =>
        hnodup.1 (h ▸ List.mem_map.mpr ⟨(d1, w1), htl, rfl⟩)
      simp only [List.map_cons, List.sum_cons]
      have hhd : hd.2 * Taproot.MuSig2EUF.Guards.lookupTbl [(d1, (1 : ZMod n))] hd.1 = 0 := by
        simp [Taproot.MuSig2EUF.Guards.lookupTbl, List.find?_cons, hne.symm]
      rw [hhd, zero_add]
      exact ih htl hnodup.2

omit [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem form_eval_singleton_of_resolved {D : Type} [DecidableEq D]
    (F : LinForm D n) (hsig : List (D × ZMod n)) {d1 : D}
    (hres : F.isResolved hsig = true)
    (hnotIn : Taproot.MuSig2EUF.Guards.inTbl hsig d1 = false) :
    (F.terms.map (fun p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl [(d1, (1 : ZMod n))] p.1)).sum =
      0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hin : Taproot.MuSig2EUF.Guards.inTbl hsig p.1 = true := by
    unfold LinForm.isResolved at hres
    exact (List.all_eq_true.mp hres) p hp
  have hne : p.1 ≠ d1 := by
    intro h; rw [h, hnotIn] at hin; cases hin
  simp [Taproot.MuSig2EUF.Guards.lookupTbl, List.find?_cons, hne.symm]

/-- Single-step hazard bound for `ensureKeyList` (depth 1 and depth 2). -/
theorem ensureKeyList_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (L : List E) (rL : List (AlgRep (ZMod n)))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLlt : L.length < n)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hb : st.bad = false) :
    Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st}[
        p.2.bad = true] ≤
      ((2 * (st.taggs.length + st.tnonInts.length + st.tnons.length + st.tsigs.length) +
          L.length + (st.taggs.map (·.L.length)).sum +
          qS + qS * (st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) +
          1 : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  by_cases hfreshL : L ∉ st.taggs.map (·.L)
  · have hnoHagg : ∀ P : E, (L, P) ∉ st.hagg.map Prod.fst := by
      intro P hmem
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
      have hL : p.1.1 = L := by rw [hpe]
      have hlt : p.1.1.length < n := by rw [hL]; exact hLlt
      have hin := hinv.hagg_taggs p hp hlt
      rw [hL] at hin
      exact hfreshL hin
    set keyReps := (List.range L.length).map (canonKeyRep (2 * qS + 1) pk1 st.taggs L rL)
    set predFn : (E → ZMod n) → Bool := fun fn =>
      let coefs := L.map fn
      let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
      let repQ := AGM.linComb (2 * qS + 1) coefs keyReps
      let formB := Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons repQ
      checkTagg C qS pk1 st.taggs st.tnonInts st.tnons st.tsigs st.hsig L Qpt repQ formB
    have hfresh' : decide (L ∉ st.taggs.map (·.L)) = true := decide_eq_true hfreshL
    have hlhsLe :
        Pr{let p ← (ensureKeyList C qS pk1 L rL).run st}[p.2.bad = true] ≤
        Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
          predFn (aggCoefOf hagg' L) = true] := by
      unfold ensureKeyList
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hfresh', ↓reduceIte,
        StateT.run_set, StateT.run_map, map_pure, bind_pure_comp, Functor.map_map]
      rw [← mapM_redQueryHagg_hagg_eq L L st, prEvent_map]
      refine le_of_eq (prEvent_congr_of_support _ _ _ ?_)
      rintro ⟨coefs, st1⟩ hsup
      obtain ⟨_, _, hcoefsEq, _⟩ :=
        mapM_redQueryHagg_spec L L st st1 coefs hinv.hagg_nodup hsup
      subst hcoefsEq
      simp only [predFn, keyReps, hb, Bool.false_or]
    refine hlhsLe.trans ?_
    set predG1 : (E → ZMod n) → Bool := fun fn =>
      let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L (L.map fn)).sum
      decide (Qpt ≠ 0) &&
        (st.taggs.any (fun tg => decide (tg.Q ≠ 0 ∧ C.x Qpt = C.x tg.Q)) ||
          st.tnonInts.any (fun tn => decide (C.x Qpt = C.x tn.Q)) ||
          st.tnons.any (fun tn => decide (C.x Qpt = C.x tn.Q)) ||
          st.tsigs.any (fun ts => decide (C.x Qpt = C.x ts.Q)) ||
          decide (Qpt ∈ L) ||
          st.taggs.any (fun tg => decide (Qpt ∈ tg.L)))
    set predG3 : (E → ZMod n) → Bool := fun fn =>
      let repQ := AGM.linComb (2 * qS + 1) (L.map fn) keyReps
      let formB := Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons repQ
      Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons L repQ &&
        formB.isResolved st.hsig && decide (formB.eval st.hsig = 0)
    have hsplitPred :
        Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
          predFn (aggCoefOf hagg' L) = true] ≤
        Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
          predG1 (aggCoefOf hagg' L) = true] +
        Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
          predG3 (aggCoefOf hagg' L) = true] :=
      prEvent_bool_or_le _ _ _
    refine hsplitPred.trans ?_
    have hG1 :
        Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
          predG1 (aggCoefOf hagg' L) = true] ≤
        ((2 * (st.taggs.length + st.tnonInts.length + st.tnons.length + st.tsigs.length) +
            L.length + (st.taggs.map (·.L.length)).sum : ℕ) : ENNReal) *
          (n : ENNReal)⁻¹ := by
      by_cases hexP : ∃ Pstar ∈ L, Pstar ≠ 0
      · obtain ⟨Pstar, hPstarMem, hPstarNz⟩ := hexP
        have hLdlog : ∀ P ∈ L, ∃ d : ZMod n, P = C.mulG d := by
          intro P hP
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
          have hev := hrEval k hk
          simp only [List.getElem?_eq_getElem hk, Option.getD_some,
            AlgRep.eval_eq_mulG_dlog] at hev
          exact ⟨_, hev.symm⟩
        obtain ⟨dStar, hdStar⟩ := hLdlog Pstar hPstarMem
        have hdStarNz : dStar ≠ 0 := by
          intro h0; exact hPstarNz (by simp [hdStar, h0])
        have hcNz : (L.count Pstar : ZMod n) ≠ 0 := natCast_count_ne_zero hPstarMem hLlt
        have hmSlope : (L.count Pstar : ZMod n) * dStar ≠ 0 := mul_ne_zero hcNz hdStarNz
        refine sampleHaggList_bad_le L Pstar predG1 _ (fun baseFn => ?_)
          L st.hagg hPstarMem (hnoHagg Pstar)
        obtain ⟨dRest, hdRest⟩ := zipWith_sum_mulG_linear C Pstar dStar hdStar
          baseFn L hLdlog
        set mSlope := (L.count Pstar : ZMod n) * dStar
        have hmono : ∀ aStar : ZMod n,
            predG1 (fun P => if P = Pstar then aStar else baseFn P) = true →
            ((st.taggs.any fun tg =>
                decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                  decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tg.Q)) ||
              (st.tnonInts.any fun tn =>
                decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                  decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tn.Q)) ||
              (st.tnons.any fun tn =>
                decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                  decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tn.Q)) ||
              (st.tsigs.any fun ts =>
                decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                  decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x ts.Q)) ||
              (L.any fun P => decide (C.mulG (mSlope * aStar + dRest) = P)) ||
              ((st.taggs.flatMap (·.L)).any fun P =>
                decide (C.mulG (mSlope * aStar + dRest) = P))) = true := by
          intro aStar h
          dsimp only [predG1] at h
          rw [hdRest aStar] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
            List.mem_flatMap, decide_eq_true_eq] at h ⊢
          obtain ⟨hqNz, (((((⟨tg, htg, _, hxeq⟩ | ⟨ti, hti, hxeq⟩) | ⟨tn, htn, hxeq⟩) |
            ⟨ts, hts, hxeq⟩) | hmemL) | ⟨tg, htg, hmemTgL⟩)⟩ := h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨tg, htg, hqNz, hxeq⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨ti, hti, hqNz, hxeq⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨tn, htn, hqNz, hxeq⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨ts, hts, hqNz, hxeq⟩))
          · exact Or.inl (Or.inr ⟨_, hmemL, rfl⟩)
          · exact Or.inr ⟨_, ⟨tg, htg, hmemTgL⟩, rfl⟩
        refine (prEvent_mono _ _ _ hmono).trans ?_
        refine (prEvent_bool_or_le _ _ _).trans ?_
        refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
        refine (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl) le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl) le_rfl)
          le_rfl).trans ?_
        refine (add_le_add (add_le_add (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl)
          le_rfl) le_rfl) le_rfl).trans ?_
        have hTg := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun (tg : TaggEntry n E) aStar =>
            decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
              decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tg.Q))
          (2 * (n : ENNReal)⁻¹) st.taggs
          (fun tg _ => x_collision_le_two_inv C mSlope dRest hmSlope (C.x tg.Q))
        have hTi := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun (ti : TnonIntEntry n E) aStar =>
            decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
              decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x ti.Q))
          (2 * (n : ENNReal)⁻¹) st.tnonInts
          (fun ti _ => x_collision_le_two_inv C mSlope dRest hmSlope (C.x ti.Q))
        have hTn := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun (tn : TnonEntry n E M) aStar =>
            decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
              decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tn.Q))
          (2 * (n : ENNReal)⁻¹) st.tnons
          (fun tn _ => x_collision_le_two_inv C mSlope dRest hmSlope (C.x tn.Q))
        have hTs := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun (ts : TsigEntry n E X M) aStar =>
            decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
              decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x ts.Q))
          (2 * (n : ENNReal)⁻¹) st.tsigs
          (fun ts _ => x_collision_le_two_inv C mSlope dRest hmSlope (C.x ts.Q))
        have hInL := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun (P : E) aStar => decide (C.mulG (mSlope * aStar + dRest) = P))
          (n : ENNReal)⁻¹ L
          (fun P _ => pt_collision_le_inv C mSlope dRest hmSlope P)
        have hInTgL := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun (P : E) aStar => decide (C.mulG (mSlope * aStar + dRest) = P))
          (n : ENNReal)⁻¹ (st.taggs.flatMap (·.L))
          (fun P _ => pt_collision_le_inv C mSlope dRest hmSlope P)
        rw [List.length_flatMap] at hInTgL
        refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hTg hTi) hTn) hTs)
          hInL) hInTgL).trans ?_
        apply le_of_eq
        push_cast
        ring
      · push Not at hexP
        have hzero : Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
            predG1 (aggCoefOf hagg' L) = true] = 0 := by
          apply prEvent_eq_zero_of_forall_not
          intro hagg'
          have hsum0 : (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L
              (L.map (aggCoefOf hagg' L))).sum = 0 := by
            have hall0 : ∀ x ∈ List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L
                (L.map (aggCoefOf hagg' L)), x = 0 := by
              intro x hx
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
              simp only [List.length_zipWith, List.length_map, min_self] at hk
              simp [hexP L[k] (List.getElem_mem hk)]
            exact List.sum_eq_zero hall0
          dsimp only [predG1]
          rw [hsum0]
          simp
        rw [hzero]
        exact zero_le
    have hG3 :
        Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
          predG3 (aggCoefOf hagg' L) = true] ≤
        ((qS + qS * (st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) +
            1 : ℕ) : ENNReal) *
          (n : ENNReal)⁻¹ := by
      by_cases hpkMem : pk1 ∈ L
      · have hcNz : (L.count pk1 : ZMod n) ≠ 0 := natCast_count_ne_zero hpkMem hLlt
        have h1 : Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
            predG3 (aggCoefOf hagg' L) = true] ≤ (n : ENNReal)⁻¹ := by
          refine sampleHaggList_bad_le L pk1 predG3 _ (fun baseFn => ?_)
            L st.hagg hpkMem (hnoHagg pk1)
          apply prEvent_unif_le_inv
          intro a1 a2 h1 h2
          obtain ⟨hcoords1, hc01⟩ := repQ_pk1_coords (2 * qS + 1) (by omega)
            pk1 st.taggs L rL baseFn a1
          obtain ⟨hcoords2, hc02⟩ := repQ_pk1_coords (2 * qS + 1) (by omega)
            pk1 st.taggs L rL baseFn a2
          set rep0 := AGM.linComb (2 * qS + 1)
            (L.map fun P => if P = pk1 then 0 else baseFn P) keyReps
          have hraw : ∀ (v : ZMod n),
              (∀ i, 0 < i → i < 2 * qS + 1 →
                (AGM.linComb (2 * qS + 1)
                  (L.map fun P => if P = pk1 then v else baseFn P) keyReps).coeff i =
                  rep0.coeff i) →
              Guards.rawLinTerms C pk1 qS st.taggs st.tnonInts st.tnons
                (AGM.linComb (2 * qS + 1)
                  (L.map fun P => if P = pk1 then v else baseFn P) keyReps) =
              Guards.rawLinTerms C pk1 qS st.taggs st.tnonInts st.tnons rep0 := by
            intro v hcv
            unfold Guards.rawLinTerms
            apply List.filterMap_congr
            intro j hj
            have hjlt : j < qS := List.mem_range.mp hj
            unfold Guards.rawLinStep
            rw [hcv (1 + 2 * j) (by omega) (by omega),
              hcv (2 + 2 * j) (by omega) (by omega)]
          simp only [predG3, Bool.and_eq_true, decide_eq_true_eq,
            Guards.buildLinForm, LinForm.mkCanon_eval] at h1 h2
          rw [hraw a1 hcoords1, hc01] at h1
          rw [hraw a2 hcoords2, hc02] at h2
          have hdiff : (L.count pk1 : ZMod n) * (a1 - a2) = 0 := by
            linear_combination h1.2 - h2.2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcNz)
        refine h1.trans ?_
        have hle : (1 : ENNReal) ≤
            ((qS + qS * (st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) +
                1 : ℕ) : ENNReal) := by
          exact_mod_cast (by omega :
            1 ≤ qS + qS * (st.tnons.length +
              st.tnons.length * st.tnonInts.sublists.length) + 1)
        simpa using mul_le_mul_of_nonneg_right hle (zero_le : (0 : ENNReal) ≤ (n : ENNReal)⁻¹)
      · by_cases hhonest : Guards.hasHonestKey pk1 st.taggs L = true
        · have hginv := hinv.guard_inv hb
          -- C: tracked parent = affine via `linForms_ok`; untracked = witness-slot split.
          have hexTg1 : ∃ tg1 ∈ st.taggs,
              tg1.Q ≠ 0 ∧ tg1.Q ∈ L ∧ Guards.hasHonestKey pk1 st.taggs tg1.L = true :=
            Guards.exists_tagg_of_hasHonestKey hhonest hpkMem
          obtain ⟨tg1, htg1Mem, htg1Q0, htg1InL, hhonTg1⟩ := hexTg1
          have hcNz : (L.count tg1.Q : ZMod n) ≠ 0 := natCast_count_ne_zero htg1InL hLlt
          by_cases htrack1 :
              Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons tg1.L tg1.repQ = true
          · have hform1Mem :
                Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons tg1.repQ ∈
                  st.linForms := (hginv.tagg_props tg1 htg1Mem).2 htrack1
            have hform1Ok := hginv.linForms_ok _ hform1Mem
            refine sampleHaggList_bad_le L tg1.Q predG3 _ (fun baseFn => ?_)
              L st.hagg htg1InL (hnoHagg tg1.Q)
            set repA : ZMod n → AlgRep (ZMod n) := fun aStar =>
              AGM.linComb (2 * qS + 1)
                (L.map fun P => if P = tg1.Q then aStar else baseFn P) keyReps
            set rep0 : AlgRep (ZMod n) := repA 0
            have haff : ∀ aStar i, i < 2 * qS + 1 →
                (repA aStar).coeff i =
                  ((L.count tg1.Q : ZMod n) * aStar) * tg1.repQ.coeff i + rep0.coeff i :=
              fun aStar => repQ_tg1_coords C (2 * qS + 1) pk1 st.taggs tg1 htg1Mem htg1Q0
                hginv.tagg_x_inj L hpkMem rL baseFn aStar
            set badZero : ZMod n → Bool := fun aStar =>
              (List.range qS).any fun j =>
                decide (tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧ (repA aStar).coeff (1 + 2 * j) = 0)
            set badRatioTnon : ZMod n → Bool := fun aStar =>
              (List.range qS).any fun j =>
                st.tnons.any fun tn =>
                  decide (tg1.repQ.coeff (2 + 2 * j) - tn.b * tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                    (repA aStar).coeff (2 + 2 * j) - tn.b * (repA aStar).coeff (1 + 2 * j) = 0)
            set badRatioProd : ZMod n → Bool := fun aStar =>
              (List.range qS).any fun j =>
                st.tnons.any fun tn =>
                  st.tnonInts.sublists.any fun S =>
                    decide (tg1.repQ.coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                      (repA aStar).coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * (repA aStar).coeff (1 + 2 * j) = 0)
            set badMain : ZMod n → Bool := fun aStar =>
              predG3 (fun P => if P = tg1.Q then aStar else baseFn P) &&
                Guards.allRatiosMatched qS st.tnonInts st.tnons (repA aStar) &&
                !badZero aStar && !badRatioTnon aStar && !badRatioProd aStar
            have hmono : ∀ aStar : ZMod n,
                predG3 (fun P => if P = tg1.Q then aStar else baseFn P) = true →
                (badZero aStar || badRatioTnon aStar || badRatioProd aStar ||
                  badMain aStar) = true := by
              intro aStar h
              by_cases h1 : badZero aStar = true
              · simp [h1]
              · by_cases h2 : badRatioTnon aStar = true
                · simp [h2]
                · by_cases h3 : badRatioProd aStar = true
                  · simp [h3]
                  · by_cases h4 :
                      Guards.allRatiosMatched qS st.tnonInts st.tnons (repA aStar) = true
                    · simp [badMain, h, h1, h2, h3, h4]
                    · -- Outer `trackFormB` on `L` with `pk1 ∉ L` needs `allRatiosMatched`
                      -- on `repA`, so `predG3` already implies `h4`.
                      have htf : Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons L
                          (repA aStar) = true := by
                        simp only [predG3, Bool.and_eq_true, decide_eq_true_eq] at h
                        exact h.1.1
                      simp only [Guards.trackFormB, hpkMem, decide_false, Bool.false_or,
                        Bool.and_eq_true, hhonest, true_and] at htf
                      exact absurd htf h4
            refine (prEvent_mono _ _ _ hmono).trans ?_
            refine (prEvent_bool_or_le _ _ _).trans ?_
            refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
            refine (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl) le_rfl).trans ?_
            have hBZero : Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
                badZero aStar = true] ≤ (qS : ENNReal) * (n : ENNReal)⁻¹ := by
              have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
                (fun j aStar => decide (tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                  (repA aStar).coeff (1 + 2 * j) = 0))
                (n : ENNReal)⁻¹ (List.range qS) (fun j hj => by
                  have hjlt : j < qS := List.mem_range.mp hj
                  apply prEvent_unif_le_inv
                  intro a1 a2 h1 h2
                  rw [decide_eq_true_eq] at h1 h2
                  rw [haff a1 (1 + 2 * j) (by omega)] at h1
                  rw [haff a2 (1 + 2 * j) (by omega)] at h2
                  have hdiff : ((L.count tg1.Q : ZMod n) * tg1.repQ.coeff (1 + 2 * j)) *
                      (a1 - a2) = 0 := by linear_combination h1.2 - h2.2
                  exact sub_eq_zero.mp
                    ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hcNz h1.1)))
              simpa [badZero] using hr
            have hBRatioTnon : Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
                badRatioTnon aStar = true] ≤
                (qS : ENNReal) * ((st.tnons.length : ENNReal) * (n : ENNReal)⁻¹) := by
              have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
                (fun j aStar => st.tnons.any fun tn =>
                  decide (tg1.repQ.coeff (2 + 2 * j) - tn.b * tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                    (repA aStar).coeff (2 + 2 * j) - tn.b * (repA aStar).coeff (1 + 2 * j) = 0))
                ((st.tnons.length : ENNReal) * (n : ENNReal)⁻¹) (List.range qS) (fun j hj => by
                  have hjlt : j < qS := List.mem_range.mp hj
                  refine prEvent_list_any_le _ _ _ st.tnons fun tn _ => ?_
                  apply prEvent_unif_le_inv
                  intro a1 a2 h1 h2
                  rw [decide_eq_true_eq] at h1 h2
                  rw [haff a1 (2 + 2 * j) (by omega), haff a1 (1 + 2 * j) (by omega)] at h1
                  rw [haff a2 (2 + 2 * j) (by omega), haff a2 (1 + 2 * j) (by omega)] at h2
                  have hdiff : ((L.count tg1.Q : ZMod n) *
                      (tg1.repQ.coeff (2 + 2 * j) - tn.b * tg1.repQ.coeff (1 + 2 * j))) *
                      (a1 - a2) = 0 := by linear_combination h1.2 - h2.2
                  exact sub_eq_zero.mp
                    ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hcNz h1.1)))
              simpa [badRatioTnon] using hr
            have hBRatioProd : Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
                badRatioProd aStar = true] ≤
                (qS : ENNReal) * ((st.tnons.length : ENNReal) *
                  ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)) := by
              have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
                (fun j aStar => st.tnons.any fun tn => st.tnonInts.sublists.any fun S =>
                  decide (tg1.repQ.coeff (2 + 2 * j) -
                      (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                    (repA aStar).coeff (2 + 2 * j) -
                      (tn.b * Guards.sublistProd S) * (repA aStar).coeff (1 + 2 * j) = 0))
                ((st.tnons.length : ENNReal) * ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹))
                (List.range qS) (fun j hj => by
                  have hjlt : j < qS := List.mem_range.mp hj
                  refine prEvent_list_any_le _ _ _ st.tnons fun tn _ => ?_
                  refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S _ => ?_
                  apply prEvent_unif_le_inv
                  intro a1 a2 h1 h2
                  rw [decide_eq_true_eq] at h1 h2
                  rw [haff a1 (2 + 2 * j) (by omega), haff a1 (1 + 2 * j) (by omega)] at h1
                  rw [haff a2 (2 + 2 * j) (by omega), haff a2 (1 + 2 * j) (by omega)] at h2
                  have hdiff : ((L.count tg1.Q : ZMod n) *
                      (tg1.repQ.coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j))) *
                      (a1 - a2) = 0 := by linear_combination h1.2 - h2.2
                  exact sub_eq_zero.mp
                    ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hcNz h1.1)))
              simpa [badRatioProd] using hr
            have hBMain : Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
                badMain aStar = true] ≤ (n : ENNReal)⁻¹ := by
              apply prEvent_unif_le_inv
              intro a1 a2 h1 h2
              have extract : ∀ a, badMain a = true →
                  Guards.allRatiosMatched qS st.tnonInts st.tnons (repA a) = true ∧
                  (Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons (repA a)).isResolved
                    st.hsig = true ∧
                  (Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons (repA a)).eval
                    st.hsig = 0 ∧
                  (∀ j < qS, tg1.repQ.coeff (1 + 2 * j) ≠ 0 → (repA a).coeff (1 + 2 * j) ≠ 0) ∧
                  (∀ tn ∈ st.tnons, ∀ j < qS,
                    tg1.repQ.coeff (2 + 2 * j) - tn.b * tg1.repQ.coeff (1 + 2 * j) ≠ 0 →
                    (repA a).coeff (2 + 2 * j) - tn.b * (repA a).coeff (1 + 2 * j) ≠ 0) ∧
                  (∀ tn ∈ st.tnons, ∀ S ∈ st.tnonInts.sublists, ∀ j < qS,
                    tg1.repQ.coeff (2 + 2 * j) - (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j) ≠ 0 →
                    (repA a).coeff (2 + 2 * j) - (tn.b * Guards.sublistProd S) * (repA a).coeff (1 + 2 * j) ≠ 0) := by
                intro a ha
                simp only [badMain, predG3, Bool.and_eq_true,
                  Bool.not_eq_true', decide_eq_true_eq] at ha
                obtain ⟨⟨⟨⟨⟨⟨_, hres⟩, heval⟩, hall⟩, hnz0⟩, hnzT⟩, hnzP⟩ := ha
                refine ⟨hall, hres, heval, ?_, ?_, ?_⟩
                · intro j hj hu1 hA0
                  have : badZero a = true :=
                    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨hu1, hA0⟩⟩
                  rw [this] at hnz0; cases hnz0
                · intro tn htn j hj hne1 hA0
                  have : badRatioTnon a = true :=
                    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
                      List.any_eq_true.mpr ⟨tn, htn, decide_eq_true ⟨hne1, hA0⟩⟩⟩
                  rw [this] at hnzT; cases hnzT
                · intro tn htn S hS j hj hne1 hA0
                  have : badRatioProd a = true :=
                    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
                      List.any_eq_true.mpr ⟨tn, htn,
                        List.any_eq_true.mpr ⟨S, hS, decide_eq_true ⟨hne1, hA0⟩⟩⟩⟩
                  rw [this] at hnzP; cases hnzP
              obtain ⟨hall1, hres1, heval1, hnz01, hnzT1, hnzP1⟩ := extract a1 h1
              obtain ⟨hall2, hres2, heval2, hnz02, hnzT2, hnzP2⟩ := extract a2 h2
              set form1 := Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons tg1.repQ
              set form0 := Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons rep0
              by_cases hresF1 : form1.isResolved st.hsig = true
              · have hnzF1 : form1.eval st.hsig ≠ 0 := hform1Ok.2 hresF1
                have hev1 : ((L.count tg1.Q : ZMod n) * a1) * form1.eval st.hsig +
                    form0.eval st.hsig = 0 := by
                  have hraw1 := rawLinTerms_eval_affine C (pk1 := pk1) (taggs := st.taggs)
                    st.hsig (haff a1) hall1 hnz01 hnzP1
                  have hc01 := haff a1 0 (by omega)
                  simp only [form1, form0, Guards.buildLinForm, LinForm.mkCanon_eval] at heval1 ⊢
                  linear_combination heval1 - hc01 - hraw1
                have hev2 : ((L.count tg1.Q : ZMod n) * a2) * form1.eval st.hsig +
                    form0.eval st.hsig = 0 := by
                  have hraw2 := rawLinTerms_eval_affine C (pk1 := pk1) (taggs := st.taggs)
                    st.hsig (haff a2) hall2 hnz02 hnzP2
                  have hc02 := haff a2 0 (by omega)
                  simp only [form1, form0, Guards.buildLinForm, LinForm.mkCanon_eval] at heval2 ⊢
                  linear_combination heval2 - hc02 - hraw2
                have hdiff : ((L.count tg1.Q : ZMod n) * form1.eval st.hsig) * (a1 - a2) = 0 := by
                  linear_combination hev1 - hev2
                exact sub_eq_zero.mp
                  ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hcNz hnzF1))
              · have hexUnres : ∃ p ∈ form1.terms,
                    Taproot.MuSig2EUF.Guards.inTbl st.hsig p.1 = false := by
                  unfold LinForm.isResolved at hresF1
                  rw [Bool.not_eq_true, List.all_eq_false] at hresF1
                  obtain ⟨p, hp, hnot⟩ := hresF1
                  exact ⟨p, hp, Bool.eq_false_iff.mpr hnot⟩
                obtain ⟨⟨d1, w1⟩, hmem1, hnotIn1⟩ := hexUnres
                have hw1Nz : w1 ≠ 0 := hform1Ok.1.2 (d1, w1) hmem1
                have hF1 : ((Guards.rawLinTerms C pk1 qS st.taggs st.tnonInts st.tnons tg1.repQ).map
                    (fun p => p.2 * Taproot.MuSig2EUF.Guards.lookupTbl [(d1, (1 : ZMod n))] p.1)).sum
                    = w1 := by
                  have h1' := LinForm.mkCanon_eval (tg1.repQ.coeff 0)
                    (Guards.rawLinTerms C pk1 qS st.taggs st.tnonInts st.tnons tg1.repQ)
                    [(d1, (1 : ZMod n))]
                  have h2' := form_eval_singleton_of_mem form1 hform1Ok.1 hmem1
                  simp only [form1, Guards.buildLinForm, LinForm.mkCanon, LinForm.eval] at h1' h2'
                  linear_combination h2' - h1'
                have hA_zero : ∀ a,
                    (Guards.buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons (repA a)).isResolved
                      st.hsig = true →
                    ((Guards.rawLinTerms C pk1 qS st.taggs st.tnonInts st.tnons (repA a)).map
                      (fun p => p.2 *
                        Taproot.MuSig2EUF.Guards.lookupTbl [(d1, (1 : ZMod n))] p.1)).sum = 0 := by
                  intro a hresa
                  have h1' := LinForm.mkCanon_eval ((repA a).coeff 0)
                    (Guards.rawLinTerms C pk1 qS st.taggs st.tnonInts st.tnons (repA a))
                    [(d1, (1 : ZMod n))]
                  have h2' := form_eval_singleton_of_resolved _ st.hsig hresa hnotIn1
                  simp only [Guards.buildLinForm, LinForm.mkCanon, LinForm.eval] at h1' h2'
                  linear_combination h2' - h1'
                have hraw1 := rawLinTerms_eval_affine C (pk1 := pk1) (taggs := st.taggs)
                  [(d1, (1 : ZMod n))] (haff a1) hall1 hnz01 hnzP1
                have hraw2 := rawLinTerms_eval_affine C (pk1 := pk1) (taggs := st.taggs)
                  [(d1, (1 : ZMod n))] (haff a2) hall2 hnz02 hnzP2
                rw [hA_zero a1 hres1, hF1] at hraw1
                rw [hA_zero a2 hres2, hF1] at hraw2
                have hdiff : ((L.count tg1.Q : ZMod n) * w1) * (a1 - a2) = 0 := by
                  linear_combination hraw2 - hraw1
                exact sub_eq_zero.mp
                  ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hcNz hw1Nz))
            refine (add_le_add (add_le_add (add_le_add hBZero hBRatioTnon) hBRatioProd)
                hBMain).trans ?_
            apply le_of_eq
            push_cast
            ring
          · -- C hard arm: ¬trackFormB ⇒ ¬allRatiosMatched on parent. Split witness
            -- slot into c1=0 (unique) vs matched non-parent ratio (union bound).
            refine sampleHaggList_bad_le L tg1.Q predG3 _ (fun baseFn => ?_)
              L st.hagg htg1InL (hnoHagg tg1.Q)
            set repA : ZMod n → AlgRep (ZMod n) := fun aStar =>
              AGM.linComb (2 * qS + 1)
                (L.map fun P => if P = tg1.Q then aStar else baseFn P) keyReps
            have haff : ∀ aStar i, i < 2 * qS + 1 →
                (repA aStar).coeff i =
                  ((L.count tg1.Q : ZMod n) * aStar) * tg1.repQ.coeff i +
                    (repA 0).coeff i :=
              fun aStar => repQ_tg1_coords C (2 * qS + 1) pk1 st.taggs tg1 htg1Mem htg1Q0
                hginv.tagg_x_inj L hpkMem rL baseFn aStar
            have hnotHall : Guards.allRatiosMatched qS st.tnonInts st.tnons tg1.repQ =
                false := by
              by_contra hne
              have hall : Guards.allRatiosMatched qS st.tnonInts st.tnons tg1.repQ =
                  true := by
                simpa [Bool.not_eq_false] using hne
              exact htrack1 (Guards.trackFormB_of_hasHonestKey hhonTg1 hall)
            have hexJ : ∃ j ∈ List.range qS,
                tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                  Guards.findLinBSlot st.tnonInts st.tnons
                    (tg1.repQ.coeff (2 + 2 * j) / tg1.repQ.coeff (1 + 2 * j)) = none := by
              have hfalse :
                  ((List.range qS).all fun j =>
                    let c1 := tg1.repQ.coeff (1 + 2 * j)
                    decide (c1 = 0) ||
                      (Guards.findLinBSlot st.tnonInts st.tnons
                        (tg1.repQ.coeff (2 + 2 * j) / c1)).isSome) = false := by
                simpa [Guards.allRatiosMatched] using hnotHall
              rw [List.all_eq_false] at hfalse
              obtain ⟨j, hj, hslot⟩ := hfalse
              by_cases hc1 : tg1.repQ.coeff (1 + 2 * j) = 0
              · simp [hc1] at hslot
              · refine ⟨j, hj, Ne.intro hc1, ?_⟩
                have his :
                    (Guards.findLinBSlot st.tnonInts st.tnons
                      (tg1.repQ.coeff (2 + 2 * j) /
                        tg1.repQ.coeff (1 + 2 * j))).isSome = false := by
                  simpa [hc1, decide_false, Bool.false_or] using hslot
                cases hfl :
                    Guards.findLinBSlot st.tnonInts st.tnons
                      (tg1.repQ.coeff (2 + 2 * j) / tg1.repQ.coeff (1 + 2 * j)) with
                | none => rfl
                | some _ => simp [hfl] at his
            obtain ⟨j, hj, hq1, hnone⟩ := hexJ
            have hjlt : j < qS := List.mem_range.mp hj
            have hparentNe : ∀ tn ∈ st.tnons, ∀ S ∈ st.tnonInts.sublists,
                tg1.repQ.coeff (2 + 2 * j) -
                  (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j) ≠ 0 := by
              intro tn htn S hS heq
              have hprod := Guards.findLinBSlot_none_ne hnone tn htn S hS
              have : tn.b * Guards.sublistProd S =
                  tg1.repQ.coeff (2 + 2 * j) / tg1.repQ.coeff (1 + 2 * j) := by
                have hq1ne : tg1.repQ.coeff (1 + 2 * j) ≠ 0 := hq1
                have hq2eq : tg1.repQ.coeff (2 + 2 * j) =
                    (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j) := by
                  linear_combination heq
                rw [hq2eq]
                exact (mul_div_cancel_right₀ _ hq1ne).symm
              exact hprod this
            set badZ : ZMod n → Bool := fun aStar =>
              predG3 (fun P => if P = tg1.Q then aStar else baseFn P) &&
                decide ((repA aStar).coeff (1 + 2 * j) = 0)
            set badM : ZMod n → Bool := fun aStar =>
              predG3 (fun P => if P = tg1.Q then aStar else baseFn P) &&
                decide ((repA aStar).coeff (1 + 2 * j) ≠ 0)
            have hmono : ∀ aStar : ZMod n,
                predG3 (fun P => if P = tg1.Q then aStar else baseFn P) = true →
                (badZ aStar || badM aStar) = true := by
              intro aStar h
              by_cases hc : (repA aStar).coeff (1 + 2 * j) = 0
              · simp [badZ, h, hc]
              · have hc' : ¬(repA aStar).coeff (1 + 2 * j) = 0 := hc
                simp [badM, h, hc']
            refine (prEvent_mono _ _ _ hmono).trans ?_
            refine (prEvent_bool_or_le _ _ _).trans ?_
            have hBZ : Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
                badZ aStar = true] ≤ (n : ENNReal)⁻¹ := by
              apply prEvent_unif_le_inv
              intro a1 a2 h1 h2
              have ha1 : (repA a1).coeff (1 + 2 * j) = 0 := by
                simp only [badZ, Bool.and_eq_true, decide_eq_true_eq] at h1
                exact h1.2
              have ha2 : (repA a2).coeff (1 + 2 * j) = 0 := by
                simp only [badZ, Bool.and_eq_true, decide_eq_true_eq] at h2
                exact h2.2
              rw [haff a1 (1 + 2 * j) (by omega)] at ha1
              rw [haff a2 (1 + 2 * j) (by omega)] at ha2
              have hdiff : ((L.count tg1.Q : ZMod n) * tg1.repQ.coeff (1 + 2 * j)) *
                  (a1 - a2) = 0 := by linear_combination ha1 - ha2
              exact sub_eq_zero.mp
                ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hcNz hq1))
            have hBM : Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
                badM aStar = true] ≤
                ((st.tnons.length : ENNReal) *
                  ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)) := by
              set badSlot : ZMod n → Bool := fun aStar =>
                st.tnons.any fun tn =>
                  st.tnonInts.sublists.any fun S =>
                    decide (tg1.repQ.coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                      (repA aStar).coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * (repA aStar).coeff (1 + 2 * j) = 0)
              have hmonoM : ∀ aStar : ZMod n, badM aStar = true → badSlot aStar = true := by
                intro aStar hm
                simp only [badM, Bool.and_eq_true, decide_eq_true_eq] at hm
                obtain ⟨hpred, hc1ne⟩ := hm
                have htf : Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons L
                    (repA aStar) = true := by
                  simp only [predG3, Bool.and_eq_true, decide_eq_true_eq] at hpred
                  exact hpred.1.1
                have hall : Guards.allRatiosMatched qS st.tnonInts st.tnons (repA aStar) =
                    true := by
                  simp only [Guards.trackFormB, hpkMem, decide_false, Bool.false_or,
                    Bool.and_eq_true, hhonest, true_and] at htf
                  exact htf
                have hall' :
                    ((List.range qS).all fun j' =>
                      let c1 := (repA aStar).coeff (1 + 2 * j')
                      decide (c1 = 0) ||
                        (Guards.findLinBSlot st.tnonInts st.tnons
                          ((repA aStar).coeff (2 + 2 * j') / c1)).isSome) = true := by
                  simpa [Guards.allRatiosMatched] using hall
                have hslotBool :
                    (decide ((repA aStar).coeff (1 + 2 * j) = 0) ||
                      (Guards.findLinBSlot st.tnonInts st.tnons
                        ((repA aStar).coeff (2 + 2 * j) /
                          (repA aStar).coeff (1 + 2 * j))).isSome) = true :=
                  (List.all_eq_true.mp hall') j hj
                have hslot :
                    (Guards.findLinBSlot st.tnonInts st.tnons
                      ((repA aStar).coeff (2 + 2 * j) /
                        (repA aStar).coeff (1 + 2 * j))).isSome = true := by
                  have hc0 :
                      decide ((repA aStar).coeff (1 + 2 * j) = 0) = false :=
                    decide_eq_false hc1ne
                  simpa [hc0, Bool.false_or] using hslotBool
                cases hfl : Guards.findLinBSlot st.tnonInts st.tnons
                    ((repA aStar).coeff (2 + 2 * j) / (repA aStar).coeff (1 + 2 * j)) with
                | none => simp [hfl] at hslot
                | some slot =>
                  rcases slot with ⟨tn, S⟩
                  have htn := Guards.findLinBSlot_some_mem_tnon hfl
                  have hS := Guards.findLinBSlot_some_mem_sublists hfl
                  have hprod := Guards.findLinBSlot_some_eq hfl
                  have heq0 : (repA aStar).coeff (2 + 2 * j) -
                      (tn.b * Guards.sublistProd S) * (repA aStar).coeff (1 + 2 * j) = 0 := by
                    have hmul :=
                      congrArg (fun z => z * (repA aStar).coeff (1 + 2 * j)) hprod.symm
                    have hcancel :
                        ((repA aStar).coeff (2 + 2 * j) / (repA aStar).coeff (1 + 2 * j)) *
                          (repA aStar).coeff (1 + 2 * j) =
                        (repA aStar).coeff (2 + 2 * j) :=
                      div_mul_cancel₀ _ hc1ne
                    linear_combination hmul - hcancel
                  exact List.any_eq_true.mpr ⟨tn, htn,
                    List.any_eq_true.mpr ⟨S, hS,
                      decide_eq_true ⟨hparentNe tn htn S hS, heq0⟩⟩⟩
              have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
                (fun tn aStar =>
                  st.tnonInts.sublists.any fun S =>
                    decide (tg1.repQ.coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j) ≠ 0 ∧
                      (repA aStar).coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * (repA aStar).coeff (1 + 2 * j) = 0))
                ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹) st.tnons
                (fun tn _ => by
                  refine prEvent_list_any_le _ _ _ st.tnonInts.sublists fun S _ => ?_
                  apply prEvent_unif_le_inv
                  intro a1 a2 h1 h2
                  rw [decide_eq_true_eq] at h1 h2
                  rw [haff a1 (2 + 2 * j) (by omega), haff a1 (1 + 2 * j) (by omega)] at h1
                  rw [haff a2 (2 + 2 * j) (by omega), haff a2 (1 + 2 * j) (by omega)] at h2
                  have hdiff : ((L.count tg1.Q : ZMod n) *
                      (tg1.repQ.coeff (2 + 2 * j) -
                        (tn.b * Guards.sublistProd S) * tg1.repQ.coeff (1 + 2 * j))) *
                      (a1 - a2) = 0 := by linear_combination h1.2 - h2.2
                  exact sub_eq_zero.mp
                    ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hcNz h1.1)))
              exact (prEvent_mono _ _ _ hmonoM).trans (by simpa [badSlot] using hr)
            refine (add_le_add hBZ hBM).trans ?_
            have hnum : (1 + st.tnons.length * st.tnonInts.sublists.length : ℕ) ≤
                qS + qS * (st.tnons.length +
                  st.tnons.length * st.tnonInts.sublists.length) + 1 := by
              have hq0 : 0 < qS := Nat.zero_lt_of_lt hjlt
              have hab : st.tnons.length * st.tnonInts.sublists.length ≤
                  qS * (st.tnons.length * st.tnonInts.sublists.length) :=
                Nat.le_mul_of_pos_left _ hq0
              have hspread : qS * (st.tnons.length * st.tnonInts.sublists.length) ≤
                  qS * (st.tnons.length +
                    st.tnons.length * st.tnonInts.sublists.length) :=
                Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
              omega
            have hrewrite :
                (n : ENNReal)⁻¹ +
                  ((st.tnons.length : ENNReal) *
                    ((st.tnonInts.sublists.length : ENNReal) * (n : ENNReal)⁻¹)) =
                  ((1 + st.tnons.length * st.tnonInts.sublists.length : ℕ) : ENNReal) *
                    (n : ENNReal)⁻¹ := by
              push_cast
              ring
            rw [hrewrite]
            exact mul_le_mul_of_nonneg_right (mod_cast hnum)
              (zero_le : (0 : ENNReal) ≤ (n : ENNReal)⁻¹)
        · have hzero : Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
              predG3 (aggCoefOf hagg' L) = true] = 0 := by
            apply prEvent_eq_zero_of_forall_not
            intro hagg'
            simp [predG3, Guards.trackFormB, hpkMem, hhonest]
          rw [hzero]
          exact zero_le
    refine (add_le_add hG1 hG3).trans ?_
    apply le_of_eq
    push_cast
    ring
  · have hfalse : decide (L ∉ st.taggs.map (·.L)) = false := decide_eq_false hfreshL
    refine le_trans (le_of_eq (?_ : _ = (0 : ENNReal))) zero_le
    apply prEvent_eq_zero_of_forall_mem_support
    intro p hp hbad
    unfold ensureKeyList at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff] at hp
    obtain ⟨⟨coefs, st1⟩, hsup, hrest⟩ := hp
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hrest
    subst hrest
    obtain ⟨_, _, _, _, _, _, hframe⟩ :=
      mapM_redQueryHagg_spec L L st st1 coefs hinv.hagg_nodup hsup
    dsimp only at hbad
    rw [hframe.bad, hb] at hbad
    cases hbad

theorem redOracleHagg_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (L : List E) (rL : List (AlgRep (ZMod n))) (P : E)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hb : st.bad = false) :
    Pr{let p ← (redOracleHagg C qS (((xs.map C.mulG)[0]?).getD 0) L rL P).run st}[
        p.2.bad = true] ≤
      ((2 * (st.taggs.length + st.tnonInts.length + st.tnons.length + st.tsigs.length) +
          L.length + (st.taggs.map (·.L.length)).sum +
          qS + qS * (st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) +
          1 : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  unfold redOracleHagg
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte, StateT.run_bind]
    have h1 : Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st >>=
          fun x => (redQueryHagg (n := n) (X := X) (M := M) (L, P)).run x.2}[p.2.bad = true] ≤
        Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st}[
          p.2.bad = true] := by
      have h := prEvent_bind_le_prEvent_add_of_support
        ((ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st)
        (fun x => (redQueryHagg (n := n) (X := X) (M := M) (L, P)).run x.2)
        (fun x => x.2.bad = true) (fun p => p.2.bad = true)
        (fun x _ hxFalse => by
          have hzero : Pr{let p ← (redQueryHagg (n := n) (X := X) (M := M) (L, P)).run x.2}[
              p.2.bad = true] = 0 := by
            apply prEvent_eq_zero_of_forall_mem_support
            intro p hp hbad
            unfold redQueryHagg at hp
            rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
            cases hfind : x.2.hagg.find? (fun q => decide (q.1 = (L, P))) with
            | some pv =>
              rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hp
              obtain ⟨_, hst⟩ := hp
              exact hxFalse (hst ▸ hbad)
            | none =>
              rw [hfind] at hp
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hp
              obtain ⟨_, _, hst⟩ := hp
              subst hst
              exact hxFalse hbad
          rw [hzero])
      simpa using h
    exact h1.trans (ensureKeyList_bad C L rL hinv hlt hrEval hb)
  · simp only [hlt, ↓reduceIte]
    refine le_trans (le_of_eq (?_ : _ = (0 : ENNReal))) zero_le
    apply prEvent_eq_zero_of_forall_mem_support
    intro p hp hbad
    unfold redQueryHagg at hp
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hfind : st.hagg.find? (fun q => decide (q.1 = (L, P))) with
    | some pv =>
      rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
      obtain ⟨_, rfl⟩ := hp
      rw [hb] at hbad; cases hbad
    | none =>
      rw [hfind] at hp
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
      obtain ⟨_, _, _, rfl⟩ := hp
      dsimp only at hbad
      rw [hb] at hbad; cases hbad

end StepBounds

/-! ## Uniform `stepEps` envelopes and `Sign'` step bound -/

/-- Per-primitive numerator unit at table envelope `capM` and key-list length cap `capK`. -/
def stepUnit (qS capM capK : ℕ) : ℕ :=
  capM * capM * (2 ^ capM) * (2 ^ capM) + (2 ^ capM) * (2 ^ capM) +
    capM * (2 ^ capM) * (2 ^ capM) + 8 * capM + (capM + 1) * capK +
    (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
      3 * capM * (2 ^ capM) + 1) * qS + 2

/-- Per-primitive hazard upper bound `stepUnit qS capM capK / n`. -/
noncomputable def stepEps (qS capM capK n : ℕ) : ENNReal :=
  (stepUnit qS capM capK : ENNReal) * (n : ENNReal)⁻¹

section StepEps

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

private theorem sum_length_le_mul {α : Type} (l : List (List α)) (capK : ℕ)
    (h : ∀ x ∈ l, x.length ≤ capK) :
    (l.map List.length).sum ≤ l.length * capK := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have h1 : hd.length ≤ capK := h hd List.mem_cons_self
    have h2 : (tl.map List.length).sum ≤ tl.length * capK :=
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem redQueryHnonInt_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (redQueryHnonInt C qS R1 R2 Q).run st}[p.2.bad = true] ≤
      stepEps qS capM capK n := by
  obtain ⟨htg, htni, htn, hts, _, _⟩ := hsz
  refine (redQueryHnonInt_bad C R1 R2 Q hinv hb).trans ?_
  unfold stepEps stepUnit
  apply mul_le_mul_of_nonneg_right _ zero_le
  have hsub : st.tnonInts.sublists.length ≤ 2 ^ capM := by
    rw [List.length_sublists]
    exact Nat.pow_le_pow_right (by omega) htni
  have h1 : st.tnonInts.sublists.length * st.tnonInts.sublists.length ≤
      (2 ^ capM) * (2 ^ capM) := Nat.mul_le_mul hsub hsub
  have h2 : st.tnons.length * st.tnonInts.sublists.length *
      st.tnons.length * st.tnonInts.sublists.length ≤
      capM * capM * (2 ^ capM) * (2 ^ capM) := by
    calc st.tnons.length * st.tnonInts.sublists.length *
          st.tnons.length * st.tnonInts.sublists.length
        = (st.tnons.length * st.tnons.length) *
          (st.tnonInts.sublists.length * st.tnonInts.sublists.length) := by ring
      _ ≤ (capM * capM) * ((2 ^ capM) * (2 ^ capM)) :=
          Nat.mul_le_mul (Nat.mul_le_mul htn htn) h1
      _ = capM * capM * (2 ^ capM) * (2 ^ capM) := by ring
  have h3 : st.tsigs.length * st.taggs.length ≤ capM * capM := Nat.mul_le_mul hts htg
  have h5 : (st.taggs.length + st.tsigs.length + 4 * st.tsigs.length * st.taggs.length) *
      qS * st.tnons.length * st.tnonInts.sublists.length ≤
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS := by
    have ha : st.taggs.length + st.tsigs.length + 4 * st.tsigs.length * st.taggs.length ≤
        4 * capM * capM + 2 * capM := by
      have : 4 * st.tsigs.length * st.taggs.length = 4 * (st.tsigs.length * st.taggs.length) := by
        ring
      have : 4 * capM * capM = 4 * (capM * capM) := by ring
      omega
    calc (st.taggs.length + st.tsigs.length + 4 * st.tsigs.length * st.taggs.length) *
          qS * st.tnons.length * st.tnonInts.sublists.length
        = ((st.taggs.length + st.tsigs.length + 4 * st.tsigs.length * st.taggs.length) *
          (st.tnons.length * st.tnonInts.sublists.length)) * qS := by ring
      _ ≤ ((4 * capM * capM + 2 * capM) * (capM * (2 ^ capM))) * qS :=
          Nat.mul_le_mul_right qS (Nat.mul_le_mul ha (Nat.mul_le_mul htn hsub))
      _ ≤ (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
            3 * capM * (2 ^ capM) + 1) * qS :=
          Nat.mul_le_mul_right qS (by nlinarith [Nat.zero_le (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM))])
  exact_mod_cast (by omega :
    1 + st.tnonInts.sublists.length * st.tnonInts.sublists.length +
      st.tnons.length * st.tnonInts.sublists.length *
        st.tnons.length * st.tnonInts.sublists.length +
      (st.taggs.length + st.tsigs.length + 4 * st.tsigs.length * st.taggs.length) *
        qS * st.tnons.length * st.tnonInts.sublists.length ≤
    capM * capM * (2 ^ capM) * (2 ^ capM) + (2 ^ capM) * (2 ^ capM) +
      capM * (2 ^ capM) * (2 ^ capM) + 8 * capM + (capM + 1) * capK +
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS + 2)

theorem redOracleHnonInt_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (redOracleHnonInt C qS R1 R2 Q).run st}[p.2.bad = true] ≤
      stepEps qS capM capK n := by
  unfold redOracleHnonInt
  by_cases hQ : Q = 0
  · simp [hQ, hb]
  · simp only [hQ, ↓reduceIte]
    exact redQueryHnonInt_bad_le_stepEps C R1 R2 Q hinv hb hsz

theorem redQueryHnon_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (redQueryHnon C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      stepEps qS capM capK n := by
  obtain ⟨htg, htni, htn, hts, _, _⟩ := hsz
  refine (redQueryHnon_bad C R1 R2 Q m hinv hb).trans ?_
  unfold stepEps stepUnit
  apply mul_le_mul_of_nonneg_right _ zero_le
  have hsub : st.tnonInts.sublists.length ≤ 2 ^ capM := by
    rw [List.length_sublists]
    exact Nat.pow_le_pow_right (by omega) htni
  have h2 : st.tnonInts.sublists.length * st.tnons.length * st.tnonInts.sublists.length ≤
      capM * (2 ^ capM) * (2 ^ capM) := by
    calc st.tnonInts.sublists.length * st.tnons.length * st.tnonInts.sublists.length
        = st.tnons.length * (st.tnonInts.sublists.length * st.tnonInts.sublists.length) := by ring
      _ ≤ capM * ((2 ^ capM) * (2 ^ capM)) := Nat.mul_le_mul htn (Nat.mul_le_mul hsub hsub)
      _ = capM * (2 ^ capM) * (2 ^ capM) := by ring
  have h4 : (st.taggs.length + 2 * st.tsigs.length) * qS * st.tnonInts.sublists.length ≤
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS := by
    calc (st.taggs.length + 2 * st.tsigs.length) * qS * st.tnonInts.sublists.length
        = ((st.taggs.length + 2 * st.tsigs.length) * st.tnonInts.sublists.length) * qS := by ring
      _ ≤ ((3 * capM) * (2 ^ capM)) * qS :=
          Nat.mul_le_mul_right qS (Nat.mul_le_mul (by omega) hsub)
      _ ≤ (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
            3 * capM * (2 ^ capM) + 1) * qS :=
          Nat.mul_le_mul_right qS (by nlinarith [Nat.zero_le (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM))])
  exact_mod_cast (by omega :
    1 + st.tnonInts.sublists.length * st.tnons.length * st.tnonInts.sublists.length +
      (st.taggs.length + 2 * st.tsigs.length) * qS * st.tnonInts.sublists.length ≤
    capM * capM * (2 ^ capM) * (2 ^ capM) + (2 ^ capM) * (2 ^ capM) +
      capM * (2 ^ capM) * (2 ^ capM) + 8 * capM + (capM + 1) * capK +
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS + 2)

theorem redOracleHnon_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R1 R2 Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (redOracleHnon C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      stepEps qS capM capK n := by
  unfold redOracleHnon
  by_cases hQ : Q = 0
  · simp [hQ, hb]
  · simp only [hQ, ↓reduceIte]
    exact redQueryHnon_bad_le_stepEps C R1 R2 Q m hinv hb hsz

theorem redQueryHsig_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (redQueryHsig C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤ stepEps qS capM capK n := by
  obtain ⟨_, htni, htn, _, hlf, _⟩ := hsz
  refine (redQueryHsig_bad C R repR Q m hinv hrepRLen hb).trans ?_
  unfold stepEps stepUnit
  apply mul_le_mul_of_nonneg_right _ zero_le
  have hsub : st.tnonInts.sublists.length ≤ 2 ^ capM := by
    rw [List.length_sublists]
    exact Nat.pow_le_pow_right (by omega) htni
  have h1 : st.tnons.length * st.tnonInts.sublists.length ≤ capM * (2 ^ capM) :=
    Nat.mul_le_mul htn hsub
  have h2 : st.tnons.length * st.tnonInts.sublists.length * qS + qS ≤
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS := by
    have : st.tnons.length * st.tnonInts.sublists.length * qS + qS =
        (st.tnons.length * st.tnonInts.sublists.length + 1) * qS := by ring
    rw [this]
    exact Nat.mul_le_mul_right qS (by nlinarith [Nat.zero_le (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM))])
  exact_mod_cast (by omega :
    st.linForms.length +
      st.tnons.length * st.tnonInts.sublists.length * qS +
      qS + 1 ≤
    capM * capM * (2 ^ capM) * (2 ^ capM) + (2 ^ capM) * (2 ^ capM) +
      capM * (2 ^ capM) * (2 ^ capM) + 8 * capM + (capM + 1) * capK +
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS + 2)

theorem redOracleHsig_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (redOracleHsig C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤ stepEps qS capM capK n := by
  unfold redOracleHsig
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp [hRQ, hb]
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte]
    exact redQueryHsig_bad_le_stepEps C R repR Q m hinv hrepRLen hb hsz

theorem ensureKeyList_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (L : List E) (rL : List (AlgRep (ZMod n)))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLlt : L.length < n)
    (hLcap : L.length ≤ capK)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st}[
        p.2.bad = true] ≤ stepEps qS capM capK n := by
  obtain ⟨htg, htni, htn, hts, _, _⟩ := hsz
  refine (ensureKeyList_bad C L rL hinv hLlt hrEval hb).trans ?_
  unfold stepEps stepUnit
  apply mul_le_mul_of_nonneg_right _ zero_le
  have hsum : (st.taggs.map (·.L.length)).sum ≤ capM * capK := by
    have h1 := sum_length_le_mul (st.taggs.map (·.L)) capK (by
      intro x hx
      obtain ⟨tg, htgMem, rfl⟩ := List.mem_map.mp hx
      exact htgCap tg htgMem)
    rw [List.map_map, List.length_map] at h1
    exact h1.trans (Nat.mul_le_mul_right capK htg)
  have hK : L.length + (st.taggs.map (·.L.length)).sum ≤ (capM + 1) * capK := by
    have : (capM + 1) * capK = capM * capK + capK := by ring
    omega
  have hsub : st.tnonInts.sublists.length ≤ 2 ^ capM := by
    rw [List.length_sublists]
    exact Nat.pow_le_pow_right (by omega) htni
  have h1 : st.tnons.length * st.tnonInts.sublists.length ≤ capM * (2 ^ capM) :=
    Nat.mul_le_mul htn hsub
  have hpow : 1 ≤ 2 ^ capM := Nat.one_le_pow capM 2 (by omega)
  have hq : qS + qS * (st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) ≤
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS := by
    have : qS + qS * (st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) =
        (1 + st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) * qS := by
      ring
    rw [this]
    have hA : capM ≤ capM * 2 ^ capM := by simpa using Nat.mul_le_mul_left capM hpow
    exact Nat.mul_le_mul_right qS (by
      nlinarith [hA, h1, htn,
        Nat.zero_le (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM))])
  exact_mod_cast (by omega :
    2 * (st.taggs.length + st.tnonInts.length + st.tnons.length + st.tsigs.length) +
      L.length + (st.taggs.map (·.L.length)).sum +
      qS + qS * (st.tnons.length + st.tnons.length * st.tnonInts.sublists.length) + 1 ≤
    capM * capM * (2 ^ capM) * (2 ^ capM) + (2 ^ capM) * (2 ^ capM) +
      capM * (2 ^ capM) * (2 ^ capM) + 8 * capM + (capM + 1) * capK +
      (4 * capM * capM * capM * (2 ^ capM) + 3 * capM * capM * (2 ^ capM) +
        3 * capM * (2 ^ capM) + 1) * qS + 2)

theorem redOracleHagg_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (L : List E) (rL : List (AlgRep (ZMod n))) (P : E)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLcap : L.length ≤ capK)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hb : st.bad = false)
    (hsz : SizeInv capM st) :
    Pr{let p ← (redOracleHagg C qS (((xs.map C.mulG)[0]?).getD 0) L rL P).run st}[
        p.2.bad = true] ≤ stepEps qS capM capK n := by
  unfold redOracleHagg
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte, StateT.run_bind]
    have h1 : Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st >>=
          fun x => (redQueryHagg (n := n) (X := X) (M := M) (L, P)).run x.2}[p.2.bad = true] ≤
        Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st}[
          p.2.bad = true] := by
      have h := prEvent_bind_le_prEvent_add_of_support
        ((ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st)
        (fun x => (redQueryHagg (n := n) (X := X) (M := M) (L, P)).run x.2)
        (fun x => x.2.bad = true) (fun p => p.2.bad = true)
        (fun x _ hxFalse => by
          have hzero : Pr{let p ← (redQueryHagg (n := n) (X := X) (M := M) (L, P)).run x.2}[
              p.2.bad = true] = 0 := by
            apply prEvent_eq_zero_of_forall_mem_support
            intro p hp hbad
            unfold redQueryHagg at hp
            rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
            cases hfind : x.2.hagg.find? (fun q => decide (q.1 = (L, P))) with
            | some pv =>
              rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hp
              obtain ⟨_, hst⟩ := hp
              exact hxFalse (hst ▸ hbad)
            | none =>
              rw [hfind] at hp
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hp
              obtain ⟨_, _, hst⟩ := hp
              subst hst
              exact hxFalse hbad
          rw [hzero])
      simpa using h
    exact h1.trans (ensureKeyList_bad_le_stepEps C L rL hinv hlt hLcap htgCap hrEval hb hsz)
  · simp only [hlt, ↓reduceIte]
    refine le_trans (le_of_eq (?_ : _ = (0 : ENNReal))) zero_le
    apply prEvent_eq_zero_of_forall_mem_support
    intro p hp hbad
    unfold redQueryHagg at hp
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hfind : st.hagg.find? (fun q => decide (q.1 = (L, P))) with
    | some pv =>
      rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
      obtain ⟨_, rfl⟩ := hp
      rw [hb] at hbad; cases hbad
    | none =>
      rw [hfind] at hp
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp
      dsimp only at hbad
      rw [hb] at hbad; cases hbad

/-- Multi-level `ensureKeyList` hazard bound across a list of level indices `ds`. -/
theorem mapM_ensureKeyList_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {aomdlSt : InteractiveState n}
    (Ls : List (List E)) (rLs : List (List (AlgRep (ZMod n)))) :
    ∀ (ds : List ℕ) (u : ℕ) (st : RedState n E X M),
      RedInv C qS xs budget st aomdlSt →
      st.bad = false →
      SizeInv u st →
      u + ds.length ≤ capM →
      (∀ tg ∈ st.taggs, tg.L.length ≤ capK) →
      (∀ d ∈ ds, ((Ls[d]?).getD []).length < n) →
      (∀ d ∈ ds, ((Ls[d]?).getD []).length ≤ capK) →
      (∀ d ∈ ds, ∀ k < ((Ls[d]?).getD []).length,
        ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1) →
      (∀ d ∈ ds, ∀ k < ((Ls[d]?).getD []).length,
        ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
          (((Ls[d]?).getD [])[k]?).getD 0) →
      Pr{let p ← (ds.mapM fun d =>
          ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
            ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st}[p.2.bad = true] ≤
        (ds.length : ENNReal) * stepEps qS capM capK n
  | [], u, st, _, hb, _, _, _, _, _, _, _ => by
    simp [hb]
  | d :: ds, u, st, hinv, hb, hsz, huM, htgCap, hLlt, hLcap, hrLen, hrEval => by
    simp only [List.mapM_cons, StateT.run_bind, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep1 : Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
          ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st}[p.2.bad = true] ≤
        stepEps qS capM capK n :=
      ensureKeyList_bad_le_stepEps C ((Ls[d]?).getD []) ((rLs[d]?).getD []) hinv
        (hLlt d List.mem_cons_self) (hLcap d List.mem_cons_self) htgCap
        (hrEval d List.mem_cons_self) hb
        (sizeInv_mono (by simp only [List.length_cons] at huM; omega) hsz)
    have htail : ∀ x ∈ support ((ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
          ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st),
        ¬ x.2.bad = true →
        Pr{let p ← ((ds.mapM fun d' =>
            ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
              ((Ls[d']?).getD []) ((rLs[d']?).getD [])).run x.2 >>=
            fun y => pure (x.1 :: y.1, y.2))}[p.2.bad = true] ≤
          (ds.length : ENNReal) * stepEps qS capM capK n := by
      rintro ⟨Qpt, st1⟩ hx hnx
      have hbad1 : st1.bad = false := Bool.eq_false_iff.mpr hnx
      have hinv1 := (ensureKeyList_spec C hinv (hLlt d List.mem_cons_self)
        (hrLen d List.mem_cons_self) (hrEval d List.mem_cons_self) hx).1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ensureKeyList_size C hx
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsz
      have hsz1 : SizeInv (u + 1) st1 :=
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have htgCap1 : ∀ tg ∈ st1.taggs, tg.L.length ≤ capK := by
        intro tg htg
        unfold ensureKeyList at hx
        rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind,
          mem_support_bind_iff] at hx
        obtain ⟨⟨coefs, st0'⟩, hm1, hm2⟩ := hx
        have htg0' := (mapM_redQueryHagg_tables_eq _ _ st st0' coefs hm1).1
        by_cases hf : ((Ls[d]?).getD []) ∉ st.taggs.map (·.L)
        · have hdec : decide (((Ls[d]?).getD []) ∉ st.taggs.map (·.L)) = true :=
            decide_eq_true hf
          simp only [hdec, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_set,
            pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
          obtain ⟨_, rfl⟩ := hm2
          rcases List.mem_cons.mp htg with rfl | hOld
          · exact hLcap d List.mem_cons_self
          · exact htgCap tg hOld
        · have hdec : decide (((Ls[d]?).getD []) ∉ st.taggs.map (·.L)) = false :=
            decide_eq_false hf
          simp only [hdec, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hm2
          obtain ⟨_, rfl⟩ := hm2
          rw [htg0'] at htg
          exact htgCap tg htg
      have hih := mapM_ensureKeyList_bad_le_stepEps (capM := capM) (capK := capK)
        Ls rLs ds (u + 1) st1 hinv1 hbad1 hsz1
        (by dsimp only [List.length_cons] at huM; omega) htgCap1
        (fun d' hd' => hLlt d' (List.mem_cons_of_mem _ hd'))
        (fun d' hd' => hLcap d' (List.mem_cons_of_mem _ hd'))
        (fun d' hd' => hrLen d' (List.mem_cons_of_mem _ hd'))
        (fun d' hd' => hrEval d' (List.mem_cons_of_mem _ hd'))
      simpa only [bind_pure_comp, prEvent_map] using hih
    have hcomb := prEvent_bind_le_prEvent_add_of_support _ _
      (fun x : E × RedState n E X M => x.2.bad = true)
      (fun p : List E × RedState n E X M => p.2.bad = true) htail
    calc Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
            ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st >>=
          fun x => (ds.mapM fun d' =>
            ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
              ((Ls[d']?).getD []) ((rLs[d']?).getD [])).run x.2 >>=
            fun y => pure (x.1 :: y.1, y.2)}[p.2.bad = true]
        ≤ Pr{let p ← (ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
              ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st}[p.2.bad = true] +
          (ds.length : ENNReal) * stepEps qS capM capK n := hcomb
      _ ≤ stepEps qS capM capK n + (ds.length : ENNReal) * stepEps qS capM capK n :=
          add_le_add hstep1 le_rfl
      _ = ((ds.length : ENNReal) + 1) * stepEps qS capM capK n := by ring

/-- Multi-level `redQueryHnonInt` hazard bound across a list of intermediate indices `js`. -/
theorem mapM_redQueryHnonInt_bad_le_stepEps {qS capM capK budget : ℕ}
    {xs : List (ZMod n)} {aomdlSt : InteractiveState n}
    (outs : List (NestedMuSig2.AggNonce E)) (Qs : List E) :
    ∀ (js : List ℕ) (u : ℕ) (st : RedState n E X M),
      RedInv C qS xs budget st aomdlSt →
      st.bad = false →
      SizeInv u st →
      u + js.length ≤ capM →
      Pr{let p ← (js.mapM fun j =>
          let outj := (outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
          redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)).run st}[p.2.bad = true] ≤
        (js.length : ENNReal) * stepEps qS capM capK n
  | [], u, st, _, hb, _, _ => by
    simp [hb]
  | j :: js, u, st, hinv, hb, hsz, huM => by
    simp only [List.mapM_cons, StateT.run_bind, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep1 : Pr{let p ← (redQueryHnonInt C qS ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1
          ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2 ((Qs[j + 1]?).getD 0)).run st}[p.2.bad = true] ≤
        stepEps qS capM capK n :=
      redQueryHnonInt_bad_le_stepEps C _ _ _ hinv hb
        (sizeInv_mono (by simp only [List.length_cons] at huM; omega) hsz)
    have htail : ∀ x ∈ support ((redQueryHnonInt C qS ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1
          ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2 ((Qs[j + 1]?).getD 0)).run st),
        ¬ x.2.bad = true →
        Pr{let p ← ((js.mapM fun j' =>
            let outj := (outs[j' + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
            redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j' + 1]?).getD 0)).run x.2 >>=
            fun y => pure (x.1 :: y.1, y.2))}[p.2.bad = true] ≤
          (js.length : ENNReal) * stepEps qS capM capK n := by
      rintro ⟨b, st1⟩ hx hnx
      have hbad1 : st1.bad = false := Bool.eq_false_iff.mpr hnx
      have hinv1 := (redQueryHnonInt_spec C hinv hx).1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := redQueryHnonInt_size C hx
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsz
      have hsz1 : SizeInv (u + 1) st1 :=
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hih := mapM_redQueryHnonInt_bad_le_stepEps (capM := capM) (capK := capK)
        outs Qs js (u + 1) st1 hinv1 hbad1 hsz1
        (by dsimp only [List.length_cons] at huM; omega)
      simpa only [bind_pure_comp, prEvent_map] using hih
    have hcomb := prEvent_bind_le_prEvent_add_of_support _ _
      (fun x : ZMod n × RedState n E X M => x.2.bad = true)
      (fun p : List (ZMod n) × RedState n E X M => p.2.bad = true) htail
    calc Pr{let p ← (redQueryHnonInt C qS ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1
            ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2 ((Qs[j + 1]?).getD 0)).run st >>=
          fun x => (js.mapM fun j' =>
            let outj := (outs[j' + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
            redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j' + 1]?).getD 0)).run x.2 >>=
            fun y => pure (x.1 :: y.1, y.2)}[p.2.bad = true]
        ≤ Pr{let p ← (redQueryHnonInt C qS ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1
              ((outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2 ((Qs[j + 1]?).getD 0)).run st}[p.2.bad = true] +
          (js.length : ENNReal) * stepEps qS capM capK n := hcomb
      _ ≤ stepEps qS capM capK n + (js.length : ENNReal) * stepEps qS capM capK n :=
          add_le_add hstep1 le_rfl
      _ = ((js.length : ENNReal) + 1) * stepEps qS capM capK n := by ring

/-- Single-step hazard bound for `redOracleSign'` at level count `Λ = sizes.length`. -/
theorem redOracleSign'_bad_le_stepEps {qS capM capK budget u : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (sid : ℕ) (m : M) (sizes honestIdxs : List ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hb : st.bad = false)
    (hsz : SizeInv u st)
    (huM : u + 2 * sizes.length ≤ capM)
    (hszCap : ∀ s ∈ sizes, s ≤ capK)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK) :
    Pr{let p ← (redOracleSign' C qS (xs.map C.mulG) sid m sizes honestIdxs q).run st}[
        p.2.bad = true] ≤
      ((2 * sizes.length + 1 : ℕ) : ENNReal) * stepEps qS capM capK n := by
  unfold redOracleSign'
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    simp [hb]
  | some pairS =>
    rcases pairS with ⟨sidFound, openS⟩
    dsimp only
    set gs := q.value.groups ()
    set Λ := sizes.length
    set Ls := (List.range Λ).map (levelKeysOf sizes gs)
    set outs := (List.range Λ).map (levelOutOf sizes gs)
    set pk1 := ((xs.map C.mulG)[0]?).getD 0
    by_cases hshape : (!signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls) = true
    · simp [hshape, hb]
    · simp only [hshape, Bool.false_eq_true, ↓reduceIte]
      have hshapeT : signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls = true := by
        simpa using hshape
      have hΛpos : 0 < Λ := by
        unfold signPrimeShapeOK at hshapeT
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshapeT
        exact hshapeT.1.1.1
      have hLlt : ∀ d ∈ List.range Λ, ((Ls[d]?).getD []).length < n := by
        intro d hd
        have hdlt : d < Λ := List.mem_range.mp hd
        unfold signPrimeShapeOK at hshapeT
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshapeT
        have hsLt : sizes[d]?.getD 0 < n := (hshapeT.1.2 d hdlt).1
        simp only [Ls, List.getElem?_map, List.getElem?_range hdlt, Option.map_some,
          Option.getD_some, levelKeysOf, List.length_map, List.length_range]
        exact hsLt
      have hLcap : ∀ d ∈ List.range Λ, ((Ls[d]?).getD []).length ≤ capK := by
        intro d hd
        have hdlt : d < Λ := List.mem_range.mp hd
        have hsCap : sizes[d] ≤ capK := hszCap sizes[d] (List.getElem_mem hdlt)
        simp only [Ls, List.getElem?_map, List.getElem?_range hdlt, Option.map_some,
          Option.getD_some, levelKeysOf, List.length_map, List.length_range,
          List.getElem?_eq_getElem hdlt, Option.getD_some]
        exact hsCap
      set rLs := (List.range Λ).map fun d =>
        (List.range (sizes[d]?.getD 0)).map fun k =>
          AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes d + 2 + k)
      have hrLen : ∀ d ∈ List.range Λ, ∀ k < ((Ls[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length =
            2 * qS + 1 := by
        intro d hd k hk
        have hdlt : d < Λ := List.mem_range.mp hd
        have hk' : k < sizes[d] := by
          simpa [Ls, levelKeysOf, hdlt, List.getElem?_eq_getElem hdlt] using hk
        simp [rLs, hdlt, hk', List.getElem?_eq_getElem hdlt]
      have hrEval : ∀ d ∈ List.range Λ, ∀ k < ((Ls[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
            (((Ls[d]?).getD [])[k]?).getD 0 := by
        intro d hd k hk
        have hdlt : d < Λ := List.mem_range.mp hd
        have hk' : k < sizes[d] := by
          simpa [Ls, levelKeysOf, hdlt, List.getElem?_eq_getElem hdlt] using hk
        have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
          rw [hinv.xs_len]; exact hinv.reps_len
        have hf := AGM.eval_flattenAt C xs st.reps hreps' q hq (levelOffset sizes d + 2 + k)
        rw [hinv.xs_len] at hf
        simp only [rLs, Ls, levelKeysOf, gs, List.getElem?_map, List.getElem?_range hdlt,
          Option.map_some, Option.getD_some, List.getElem?_eq_getElem hdlt, List.getElem?_range hk',
          hf]
        rfl
      rw [StateT.run_bind]
      have hstep1 : Pr{let p ← ((List.range Λ).mapM fun d =>
            ensureKeyList C qS pk1 ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st}[
            p.2.bad = true] ≤ (Λ : ENNReal) * stepEps qS capM capK n := by
        simpa [pk1] using mapM_ensureKeyList_bad_le_stepEps C (capM := capM) (capK := capK)
          Ls rLs (List.range Λ) u st hinv hb hsz (by simp only [List.length_range]; omega)
          htgCap hLlt hLcap hrLen hrEval
      have hmapInv : ∀ (ds : List ℕ) (st0 : RedState n E X M),
          RedInv C qS xs budget st0 aomdlSt →
          (∀ d ∈ ds, ((Ls[d]?).getD []).length < n) →
          (∀ d ∈ ds, ∀ k < ((Ls[d]?).getD []).length,
            ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length =
              2 * qS + 1) →
          (∀ d ∈ ds, ∀ k < ((Ls[d]?).getD []).length,
            ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
              (((Ls[d]?).getD [])[k]?).getD 0) →
          ∀ x ∈ support ((ds.mapM fun d =>
              ensureKeyList C qS pk1 ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st0),
            RedInv C qS xs budget x.2 aomdlSt := by
        intro ds
        induction ds with
        | nil =>
          intro st0 h0 _ _ _ x hx
          simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
          exact (Prod.mk.inj hx).2 ▸ h0
        | cons d ds ih =>
          intro st0 h0 hlt' hrl' hre' x hx
          simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hx
          obtain ⟨⟨Qpt, st1⟩, hm1, ⟨⟨Qs', st2⟩, hm2, hm3⟩⟩ := hx
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have h1 := (ensureKeyList_spec C h0 (hlt' d List.mem_cons_self)
            (hrl' d List.mem_cons_self) (hre' d List.mem_cons_self) hm1).1
          exact ih st1 h1
            (fun d' hd' => hlt' d' (List.mem_cons_of_mem _ hd'))
            (fun d' hd' => hrl' d' (List.mem_cons_of_mem _ hd'))
            (fun d' hd' => hre' d' (List.mem_cons_of_mem _ hd'))
            (Qs', st2) hm2
      have hmapHnonIntInv : ∀ (js : List ℕ) (Qs : List E) (st0 : RedState n E X M),
          RedInv C qS xs budget st0 aomdlSt →
          ∀ x ∈ support ((js.mapM fun j =>
              let outj := (outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
              redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)).run st0),
            RedInv C qS xs budget x.2 aomdlSt := by
        intro js Qs
        induction js with
        | nil =>
          intro st0 h0 x hx
          simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
          exact (Prod.mk.inj hx).2 ▸ h0
        | cons j js ih =>
          intro st0 h0 x hx
          simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hx
          obtain ⟨⟨b, st1⟩, hm1, ⟨⟨bs', st2⟩, hm2, hm3⟩⟩ := hx
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm3
          obtain ⟨_, rfl⟩ := hm3
          have h1 := (redQueryHnonInt_spec C h0 hm1).1
          exact ih st1 h1 (bs', st2) hm2
      have htail1 : ∀ x ∈ support (((List.range Λ).mapM fun d =>
            ensureKeyList C qS pk1 ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st),
          ¬ x.2.bad = true →
          Pr{let p ← (if !(decide (∀ Q ∈ x.1, Q ≠ 0) &&
                signPrimeChainOK honestIdxs Ls x.1) then pure none
              else do
                let bInts ← (List.range (Λ - 1)).mapM fun j =>
                  let outj := (outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
                  redQueryHnonInt C qS outj.R1 outj.R2 ((x.1[j + 1]?).getD 0)
                let Q₀ := (x.1[0]?).getD 0
                let out₀ := (outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
                let b₀ ← redQueryHnon C qS out₀.R1 out₀.R2 Q₀ m
                let R' := out₀.R1 + b₀.val • out₀.R2
                let R := if R' = 0 then C.G else R'
                let repR := if R' = 0 then AlgRep.gen (2 * qS + 1)
                  else (AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0)).add
                    ((AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0 + 1)).smul b₀)
                let c ← redQueryHsig C qS pk1 R repR Q₀ m
                let bCheck := b₀ * bInts.prod
                let stNow ← get
                set { stNow with
                  S := stNow.S.filter (fun p => p.1 ≠ sid)
                  S' := (sid, ⟨openS.slot, Ls, m, outs, ⟨Q₀, 1, 0⟩, bCheck, R, c⟩) :: stNow.S'
                  Q := (Ls, m) :: stNow.Q
                  tprods := ⟨bCheck⟩ :: stNow.tprods }
                pure (some (bCheck, c))).run x.2}[p.2.bad = true] ≤
            (((Λ - 1) + 2 : ℕ) : ENNReal) * stepEps qS capM capK n := by
        rintro ⟨Qs, st1⟩ hx1 hnx1
        have hbad1 : st1.bad = false := Bool.eq_false_iff.mpr hnx1
        by_cases hchain : (!(decide (∀ Q ∈ Qs, Q ≠ 0) &&
            signPrimeChainOK honestIdxs Ls Qs)) = true
        · simp [hchain, hbad1]
        · simp only [hchain, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
          have hinv1 : RedInv C qS xs budget st1 aomdlSt :=
            hmapInv (List.range Λ) st hinv hLlt hrLen hrEval (Qs, st1) hx1
          obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsz
          obtain ⟨g1, g2, g3, g4, g5, g6⟩ := mapM_ensureKeyList_size C Ls rLs
            (List.range Λ) st st1 Qs hx1
          rw [List.length_range] at g1 g5
          have hsz1 : SizeInv (u + Λ) st1 :=
            ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          have hstep2 : Pr{let p ← ((List.range (Λ - 1)).mapM fun j =>
                let outj := (outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
                redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)).run st1}[
                p.2.bad = true] ≤ ((Λ - 1 : ℕ) : ENNReal) * stepEps qS capM capK n := by
            have h := mapM_redQueryHnonInt_bad_le_stepEps C (capM := capM) (capK := capK)
              outs Qs (List.range (Λ - 1)) (u + Λ) st1 hinv1 hbad1 hsz1
              (by simp only [List.length_range]; omega)
            simpa using h
          have htail2 : ∀ y ∈ support (((List.range (Λ - 1)).mapM fun j =>
                let outj := (outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
                redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)).run st1),
              ¬ y.2.bad = true →
              Pr{let p ← (do
                  let Q₀ := (Qs[0]?).getD 0
                  let out₀ := (outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
                  let b₀ ← redQueryHnon C qS out₀.R1 out₀.R2 Q₀ m
                  let R' := out₀.R1 + b₀.val • out₀.R2
                  let R := if R' = 0 then C.G else R'
                  let repR := if R' = 0 then AlgRep.gen (2 * qS + 1)
                    else (AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0)).add
                      ((AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0 + 1)).smul b₀)
                  let c ← redQueryHsig C qS pk1 R repR Q₀ m
                  let bCheck := b₀ * y.1.prod
                  let stNow ← get
                  set { stNow with
                    S := stNow.S.filter (fun p => p.1 ≠ sid)
                    S' := (sid, ⟨openS.slot, Ls, m, outs, ⟨Q₀, 1, 0⟩, bCheck, R, c⟩) :: stNow.S'
                    Q := (Ls, m) :: stNow.Q
                    tprods := ⟨bCheck⟩ :: stNow.tprods }
                  pure (some (bCheck, c))).run y.2}[p.2.bad = true] ≤
                (2 : ENNReal) * stepEps qS capM capK n := by
            rintro ⟨bInts, st2⟩ hy2 hny2
            have hbad2 : st2.bad = false := Bool.eq_false_iff.mpr hny2
            have hinv2 : RedInv C qS xs budget st2 aomdlSt :=
              hmapHnonIntInv (List.range (Λ - 1)) Qs st1 hinv1 (bInts, st2) hy2
            obtain ⟨i1, i2, i3, i4, i5, i6⟩ := mapM_redQueryHnonInt_size C outs Qs
              (List.range (Λ - 1)) st1 st2 bInts hy2
            rw [List.length_range] at i2
            have hsz2 : SizeInv (u + Λ) st2 :=
              ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
            rw [StateT.run_bind]
            have hstep3 : Pr{let p ← (redQueryHnon C qS ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1
                  ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2 ((Qs[0]?).getD 0) m).run st2}[
                  p.2.bad = true] ≤ stepEps qS capM capK n :=
              redQueryHnon_bad_le_stepEps C _ _ _ m hinv2 hbad2
                (sizeInv_mono (by omega) hsz2)
            have htail3 : ∀ z ∈ support ((redQueryHnon C qS ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1
                  ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2 ((Qs[0]?).getD 0) m).run st2),
                ¬ z.2.bad = true →
                Pr{let p ← (do
                    let Q₀ := (Qs[0]?).getD 0
                    let out₀ := (outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
                    let R' := out₀.R1 + z.1.val • out₀.R2
                    let R := if R' = 0 then C.G else R'
                    let repR := if R' = 0 then AlgRep.gen (2 * qS + 1)
                      else (AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0)).add
                        ((AGM.flattenAt (2 * qS + 1) st.reps q
                          (levelOffset sizes 0 + 1)).smul z.1)
                    let c ← redQueryHsig C qS pk1 R repR Q₀ m
                    let bCheck := z.1 * bInts.prod
                    let stNow ← get
                    set { stNow with
                      S := stNow.S.filter (fun p => p.1 ≠ sid)
                      S' := (sid, ⟨openS.slot, Ls, m, outs, ⟨Q₀, 1, 0⟩, bCheck, R, c⟩) :: stNow.S'
                      Q := (Ls, m) :: stNow.Q
                      tprods := ⟨bCheck⟩ :: stNow.tprods }
                    pure (some (bCheck, c))).run z.2}[p.2.bad = true] ≤
                  stepEps qS capM capK n := by
              rintro ⟨b₀, st3⟩ hz3 hnz3
              have hbad3 : st3.bad = false := Bool.eq_false_iff.mpr hnz3
              have hinv3 := (redQueryHnon_spec C hinv2 hz3).1
              obtain ⟨j1, j2, j3, j4, j5, j6⟩ := redQueryHnon_size C hz3
              have hsz3 : SizeInv (u + Λ + 1) st3 :=
                ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
              set R' := ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1 + b₀.val • ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2
              set R := if R' = 0 then C.G else R'
              set repR := if R' = 0 then AlgRep.gen (2 * qS + 1)
                else (AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0)).add
                  ((AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0 + 1)).smul b₀)
              have hrepRLen : repR.betas.length = 2 * qS + 1 := by
                dsimp only [repR]
                split_ifs <;> simp [AlgRep.gen, AlgRep.add, AlgRep.smul]
              simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_map,
                pure_bind, StateT.run_pure, bind_pure_comp, prEvent_map, map_pure]
              exact redQueryHsig_bad_le_stepEps C (capK := capK) R repR ((Qs[0]?).getD 0) m hinv3
                hrepRLen hbad3 (sizeInv_mono (v := capM) (by omega) hsz3)
            have hcomb3 := prEvent_bind_le_prEvent_add_of_support _ _
              (fun z : ZMod n × RedState n E X M => z.2.bad = true)
              (fun p : Option (ZMod n × ZMod n) × RedState n E X M => p.2.bad = true) htail3
            calc _ ≤ Pr{let p ← (redQueryHnon C qS ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R1
                    ((outs[0]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)).R2 ((Qs[0]?).getD 0) m).run st2}[p.2.bad = true] +
                  stepEps qS capM capK n := hcomb3
              _ ≤ stepEps qS capM capK n + stepEps qS capM capK n := add_le_add hstep3 le_rfl
              _ = (2 : ENNReal) * stepEps qS capM capK n := by ring
          have hcomb2 := prEvent_bind_le_prEvent_add_of_support _ _
            (fun y : List (ZMod n) × RedState n E X M => y.2.bad = true)
            (fun p : Option (ZMod n × ZMod n) × RedState n E X M => p.2.bad = true) htail2
          calc _ ≤ Pr{let p ← ((List.range (Λ - 1)).mapM fun j =>
                  let outj := (outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
                  redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)).run st1}[
                  p.2.bad = true] + (2 : ENNReal) * stepEps qS capM capK n := hcomb2
            _ ≤ ((Λ - 1 : ℕ) : ENNReal) * stepEps qS capM capK n +
                (2 : ENNReal) * stepEps qS capM capK n := add_le_add hstep2 le_rfl
            _ = (((Λ - 1) + 2 : ℕ) : ENNReal) * stepEps qS capM capK n := by push_cast; ring
      have hcomb1 := prEvent_bind_le_prEvent_add_of_support _ _
        (fun x : List E × RedState n E X M => x.2.bad = true)
        (fun p : Option (ZMod n × ZMod n) × RedState n E X M => p.2.bad = true) htail1
      calc _ ≤ Pr{let p ← ((List.range Λ).mapM fun d =>
              ensureKeyList C qS pk1 ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st}[
              p.2.bad = true] +
            (((Λ - 1) + 2 : ℕ) : ENNReal) * stepEps qS capM capK n := hcomb1
        _ ≤ (Λ : ENNReal) * stepEps qS capM capK n +
            (((Λ - 1) + 2 : ℕ) : ENNReal) * stepEps qS capM capK n := add_le_add hstep1 le_rfl
        _ = ((2 * sizes.length + 1 : ℕ) : ENNReal) * stepEps qS capM capK n := by
            have hΛeq : Λ + ((Λ - 1) + 2) = 2 * sizes.length + 1 := by omega
            have : (Λ : ENNReal) * stepEps qS capM capK n +
                (((Λ - 1) + 2 : ℕ) : ENNReal) * stepEps qS capM capK n =
                ((Λ + ((Λ - 1) + 2) : ℕ) : ENNReal) * stepEps qS capM capK n := by
              push_cast; ring
            rw [this, hΛeq]

end StepEps

end Taproot.NestedEUF.Probability
