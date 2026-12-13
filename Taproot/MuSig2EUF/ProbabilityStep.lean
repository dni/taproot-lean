import Taproot.MuSig2EUF.Reduction

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

/-!
# Single-step hazard bounds on `checkTagg`, `checkTnon`, and `checkTsig`

Half 1 of Slice 3b: bounds the probability that a single fresh random-oracle
assignment in `ensureKeyListProb`, `redQueryHnonProb`, or `redQueryHsigProb`
transitions `bad` from `false` to `true`, under `RedInv`.
-/

namespace Taproot.MuSig2EUF.Probability

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec aomdlHandler)
open Extraction (signCoeff signCoeff_sq forgeRep forgeRep_coeff)
open Guards (LinForm TaggEntry TnonEntry TsigEntry tsigRepF checkTagg checkTnon checkTsig)
open Reduction

section Primitives

theorem prEvent_bind_le_const {α β : Type} (mx : ProbComp α)
    (f : α → ProbComp β) (p : β → Prop) (c : ENNReal)
    (hf : ∀ x ∈ support mx, Pr{let y ← f x}[p y] ≤ c) :
    Pr{let y ← mx >>= f}[p y] ≤ c := by
  have h := prEvent_bind_le_prEvent_add_of_support mx f (fun _ => False) p
    (fun x hx _ => hf x hx)
  simpa only [prEvent_false, zero_add] using h

private theorem prEvent_query_comm {β γ : Type} (k : ℕ) (my : ProbComp β)
    (g : Fin (k + 1) → β → ProbComp γ) (p : γ → Prop) :
    prEvent (p <$> ((unifSpec.query k : ProbComp (Fin (k + 1))) >>=
        fun u => my >>= fun y => g u y)) =
      prEvent (p <$> (my >>= fun y =>
        (unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u => g u y)) := by
  induction my using OracleComp.inductionOn generalizing g with
  | pure b => simp only [pure_bind]
  | query_bind l ky ihy =>
    change prEvent (p <$> ((unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u =>
        (unifSpec.query l : ProbComp (Fin (l + 1))) >>= fun v => ky v >>= fun y => g u y)) =
      prEvent (p <$> ((unifSpec.query l : ProbComp (Fin (l + 1))) >>= fun v =>
        ky v >>= fun y => (unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u => g u y))
    rw [prEvent_bind_eq_sum_fintype, prEvent_bind_eq_sum_fintype]
    conv_rhs =>
      arg 2; ext v; rw [← ihy v g]
    simp_rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    exact mul_left_comm _ _ _

theorem prEvent_bind_comm {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ProbComp γ) (p : γ → Prop) :
    prEvent (p <$> (mx >>= fun x => my >>= fun y => f x y)) =
      prEvent (p <$> (my >>= fun y => mx >>= fun x => f x y)) := by
  induction mx using OracleComp.inductionOn generalizing f with
  | pure a => simp only [pure_bind]
  | query_bind k kx ihx =>
    simp only [bind_assoc]
    trans prEvent (p <$> ((unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u =>
      my >>= fun y => kx u >>= fun x => f x y))
    · exact prEvent_bind_congr _ _ _ p p (fun u => ihx u f)
    · exact prEvent_query_comm k my (fun u y => kx u >>= fun x => f x y) p

theorem prEvent_bool_or_le {α : Type} (mx : ProbComp α) (p q : α → Bool) :
    Pr{let x ← mx}[(p x || q x) = true] ≤
      Pr{let x ← mx}[p x = true] + Pr{let x ← mx}[q x = true] :=
  (prEvent_mono mx _ (fun x => p x = true ∨ q x = true)
    (fun _ h => Bool.or_eq_true_iff.mp h)).trans (prEvent_or_le _ _ _)

theorem prEvent_list_any_le {α β : Type} (mx : ProbComp α)
    (f : β → α → Bool) (c : ENNReal) :
    ∀ (l : List β),
      (∀ t ∈ l, Pr{let x ← mx}[f t x = true] ≤ c) →
      Pr{let x ← mx}[l.any (fun t => f t x) = true] ≤ (l.length : ENNReal) * c
  | [], _ => by simp
  | hd :: tl, h => by
    simp only [List.any_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (prEvent_bool_or_le mx (f hd) (fun x => tl.any fun t => f t x)).trans ?_
    have hhd := h hd List.mem_cons_self
    have htl := prEvent_list_any_le mx f c tl (fun t ht => h t (List.mem_cons_of_mem _ ht))
    calc
      Pr{let x ← mx}[f hd x = true] + Pr{let x ← mx}[(tl.any fun t => f t x) = true]
          ≤ c + (tl.length : ENNReal) * c := add_le_add hhd htl
      _ = ((tl.length : ENNReal) + 1) * c := by rw [add_mul, one_mul, add_comm]

theorem prEvent_unif_le_inv {n : ℕ} [Fact n.Prime] (pred : ZMod n → Bool)
    (huniq : ∀ x y : ZMod n, pred x = true → pred y = true → x = y) :
    Pr{let x ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[pred x = true] ≤
      (n : ENNReal)⁻¹ := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  by_cases hex : ∃ x₀, pred x₀ = true
  · obtain ⟨x₀, hx₀⟩ := hex
    refine (prEvent_mono _ _ (· = x₀) (fun x hx => huniq x x₀ hx hx₀)).trans ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card]
  · push_neg at hex
    have h0 : Pr{let x ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[pred x = true] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ (fun x => by simp [hex x])
    rw [h0]
    exact zero_le

theorem prEvent_unif_le_two_inv {n : ℕ} [Fact n.Prime] (pred : ZMod n → Bool)
    (htwo : ∀ x₀ : ZMod n, pred x₀ = true →
      ∃ x₁ : ZMod n, ∀ x, pred x = true → x = x₀ ∨ x = x₁) :
    Pr{let x ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[pred x = true] ≤
      2 * (n : ENNReal)⁻¹ := by
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  by_cases hex : ∃ x₀, pred x₀ = true
  · obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨x₁, hx₁⟩ := htwo x₀ hx₀
    refine (prEvent_mono _ _ (fun x => x = x₀ ∨ x = x₁)
      (fun x hx => hx₁ x hx)).trans ?_
    refine (prEvent_or_le _ _ _).trans ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton,
      SampleableType.prEvent_uniformSample_eq_singleton, ZMod.card, two_mul]
  · push_neg at hex
    have h0 : Pr{let x ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[pred x = true] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ (fun x => by simp [hex x])
    rw [h0]
    exact zero_le

end Primitives

section StepBounds

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem natCast_count_ne_zero {L : List E} {P : E}
    (hmem : P ∈ L) (hlt : L.length < n) :
    (L.count P : ZMod n) ≠ 0 := by
  have hcPos : 0 < L.count P := List.count_pos_iff.mpr hmem
  have hcLt : L.count P < n := lt_of_le_of_lt (List.count_le_length) hlt
  intro h0
  exact Nat.not_dvd_of_pos_of_lt hcPos hcLt ((ZMod.natCast_eq_zero_iff _ n).mp h0)

omit [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem signCoeff_ne_zero (b : Bool) : signCoeff (n := n) b ≠ 0 := by
  intro h0
  have hsq := signCoeff_sq (n := n) b
  rw [h0, mul_zero] at hsq
  exact zero_ne_one hsq

/-! ## `Tnon` single-step hazard bound -/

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

/-- Single-step hazard bound for `redQueryHnonProb`: at most
`(tnons.length + (taggs.length + 2 * tsigs.length) * qS) / n`. -/
theorem redQueryHnonProb_bad (qS : ℕ) (R1 R2 Q : E) (m : M)
    (st : RedState n E X M) (hb : st.bad = false) :
    Pr{let p ← (redQueryHnonProb C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      ((st.tnons.length + (st.taggs.length + 2 * st.tsigs.length) * qS : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  unfold redQueryHnonProb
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
        (st.tnons.any fun tn => decide (tn.b = b)) = true] ≤
        (st.tnons.length : ENNReal) * (n : ENNReal)⁻¹ := by
      refine prEvent_list_any_le _ _ _ st.tnons fun tn _ => ?_
      apply prEvent_unif_le_inv
      intro b1 b2 h1 h2
      rw [decide_eq_true_eq] at h1 h2
      exact h1.symm.trans h2
    have hG5Q : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.taggs.any fun tg => (List.range qS).any fun j =>
          decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
            tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j) = 0)) = true] ≤
        (st.taggs.length : ENNReal) * ((qS : ENNReal) * (n : ENNReal)⁻¹) := by
      refine prEvent_list_any_le _ _ _ st.taggs fun tg _ => ?_
      have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
        (fun j b => decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
          tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j) = 0))
        (n : ENNReal)⁻¹ (List.range qS) (fun j _ => ratio_pred_le_inv tg.repQ j)
      simpa using hr
    have hG5R : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.tsigs.any fun ts => (List.range qS).any fun j =>
          decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
            ts.repR.coeff (2 + 2 * j) - b * ts.repR.coeff (1 + 2 * j) = 0)) = true] ≤
        (st.tsigs.length : ENNReal) * ((qS : ENNReal) * (n : ENNReal)⁻¹) := by
      refine prEvent_list_any_le _ _ _ st.tsigs fun ts _ => ?_
      have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
        (fun j b => decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
          ts.repR.coeff (2 + 2 * j) - b * ts.repR.coeff (1 + 2 * j) = 0))
        (n : ENNReal)⁻¹ (List.range qS) (fun j _ => ratio_pred_le_inv ts.repR j)
      simpa using hr
    have hG5F : Pr{let b ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        (st.tsigs.any fun ts =>
          match ts.matchedTagg with
          | none => false
          | some tg =>
            let rf := tsigRepF C ts tg
            (List.range qS).any fun j =>
              decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
                rf.coeff (2 + 2 * j) - b * rf.coeff (1 + 2 * j) = 0)) = true] ≤
        (st.tsigs.length : ENNReal) * ((qS : ENNReal) * (n : ENNReal)⁻¹) := by
      refine prEvent_list_any_le _ _ _ st.tsigs fun ts _ => ?_
      cases ts.matchedTagg with
      | none => simp
      | some tg =>
        have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun j b => decide ((tsigRepF C ts tg).coeff (1 + 2 * j) ≠ 0 ∧
            (tsigRepF C ts tg).coeff (2 + 2 * j) -
              b * (tsigRepF C ts tg).coeff (1 + 2 * j) = 0))
          (n : ENNReal)⁻¹ (List.range qS) (fun j _ => ratio_pred_le_inv (tsigRepF C ts tg) j)
        simpa using hr
    refine (add_le_add (add_le_add (add_le_add hG4 hG5Q) hG5R) hG5F).trans ?_
    apply le_of_eq
    push_cast
    ring

theorem redOracleHnonProb_bad (qS : ℕ) (R1 R2 Q : E) (m : M)
    (st : RedState n E X M) (hb : st.bad = false) :
    Pr{let p ← (redOracleHnonProb C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      ((st.tnons.length + (st.taggs.length + 2 * st.tsigs.length) * qS : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  unfold redOracleHnonProb
  by_cases hQ : Q = 0
  · simp [hQ, hb]
  · simp only [hQ, ↓reduceIte]
    exact redQueryHnonProb_bad C qS R1 R2 Q m st hb

/-! ## `Tsig` single-step hazard bound -/

/-- Single-step hazard bound for `redQueryHsigProb`: at most
`(linForms.length + tnons.length * qS + qS + 1) / n`. -/
theorem redQueryHsigProb_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false) :
    Pr{let p ← (redQueryHsigProb C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤
      ((st.linForms.length + st.tnons.length * qS + qS + 1 : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  set dom : HsigDom X M := (C.x R, C.x Q, m)
  have hginv := hinv.guard_inv hb
  unfold redQueryHsigProb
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
          ((st.linForms.length + st.tnons.length * qS + qS + 1 : ℕ) : ENNReal) := by
        exact_mod_cast (by omega : st.linForms.length ≤
          st.linForms.length + st.tnons.length * qS + qS + 1)
      exact mul_le_mul_of_nonneg_right hle zero_le
    | some tg =>
      have htgMem : tg ∈ st.taggs := List.mem_of_find?_eq_some hmTg
      have htgProps := hginv.tagg_props tg htgMem
      have hrepQLen : tg.repQ.betas.length = 2 * qS + 1 := htgProps.1
      have hlenEq : repR.betas.length = tg.repQ.betas.length := hrepRLen.trans hrepQLen.symm
      set eps := signCoeff (n := n) (C.hasEvenY R)
      set gQ := signCoeff (n := n) (C.hasEvenY tg.Q)
      have hgQNz : gQ ≠ 0 := signCoeff_ne_zero (C.hasEvenY tg.Q)
      set formA := Guards.buildLinForm C qS st.taggs st.tnons repR
      refine (prEvent_bool_or_le _ _ _).trans ?_
      refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (prEvent_bool_or_le _ _ _) le_rfl) le_rfl).trans ?_
      have hG6a : Pr{let e ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
          (st.tnons.any fun tn => (List.range qS).any fun j =>
            let uQ := tg.repQ.coeff (2 + 2 * j) - tn.b * tg.repQ.coeff (1 + 2 * j)
            let rf := forgeRep repR tg.repQ (C.hasEvenY R) e gQ
            decide (uQ ≠ 0 ∧
              rf.coeff (2 + 2 * j) - tn.b * rf.coeff (1 + 2 * j) = 0)) = true] ≤
          (st.tnons.length : ENNReal) * ((qS : ENNReal) * (n : ENNReal)⁻¹) := by
        refine prEvent_list_any_le _ _ _ st.tnons fun tn _ => ?_
        have hr := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun j e =>
            let uQ := tg.repQ.coeff (2 + 2 * j) - tn.b * tg.repQ.coeff (1 + 2 * j)
            let rf := forgeRep repR tg.repQ (C.hasEvenY R) e gQ
            decide (uQ ≠ 0 ∧ rf.coeff (2 + 2 * j) - tn.b * rf.coeff (1 + 2 * j) = 0))
          (n : ENNReal)⁻¹ (List.range qS) (fun j _ => by
            apply prEvent_unif_le_inv
            intro e1 e2 h1 h2
            rw [decide_eq_true_eq] at h1 h2
            rw [forgeRep_coeff hlenEq, forgeRep_coeff hlenEq] at h1 h2
            have hdiff : (e1 - e2) * (gQ * (tg.repQ.coeff (2 + 2 * j) -
                tn.b * tg.repQ.coeff (1 + 2 * j))) = 0 := by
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
          (if !(decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
              decide (dom ∉ tg.formB.keys)) then false
           else
             let formD := LinForm.scaleAdd eps formA (e * gQ) tg.formB
             if tg.formB.isResolved st.hsig then
               formA.isResolved st.hsig && decide (formD.eval st.hsig = 0)
             else
               match tg.formB.terms.find? (fun p => !Guards.inTbl st.hsig p.1) with
               | none => false
               | some (d1, wB1) =>
                 decide (eps * formA.coeffOf d1 + (e * gQ) * wB1 = 0)) = true] ≤
          (n : ENNReal)⁻¹ := by
        by_cases hguard : (!(decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
            decide (dom ∉ tg.formB.keys))) = true
        · simp only [hguard, ↓reduceIte, Bool.false_eq_true, prEvent_false]
          try exact zero_le
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
          have hpkIn : pk1 ∈ tg.L := by
            have hg : (decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
                decide (dom ∉ tg.formB.keys)) = true := by simpa using hguard
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
            exact hg.1.1
          have hformBMem : tg.formB ∈ st.linForms := htgProps.2.2 hpkIn
          have hformBOk := hginv.linForms_ok tg.formB hformBMem
          by_cases hresB : tg.formB.isResolved st.hsig = true
          · simp only [hresB, ↓reduceIte]
            have hevalBNz : tg.formB.eval st.hsig ≠ 0 := hformBOk.2 hresB
            apply prEvent_unif_le_inv
            intro e1 e2 h1 h2
            simp only [Bool.and_eq_true, decide_eq_true_eq,
              LinForm.scaleAdd_eval] at h1 h2
            have hdiff : (e1 - e2) * (gQ * tg.formB.eval st.hsig) = 0 := by
              linear_combination h1.2 - h2.2
            exact sub_eq_zero.mp
              ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero hgQNz hevalBNz))
          · simp only [hresB, Bool.false_eq_true, ↓reduceIte]
            cases hfTerm : tg.formB.terms.find? (fun p => !Guards.inTbl st.hsig p.1) with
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
      apply le_of_eq
      push_cast
      ring

theorem redOracleHsigProb_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false) :
    Pr{let p ← (redOracleHsigProb C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤
      ((st.linForms.length + st.tnons.length * qS + qS + 1 : ℕ) : ENNReal) *
        (n : ENNReal)⁻¹ := by
  unfold redOracleHsigProb
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp [hRQ, hb]
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte]
    exact redQueryHsigProb_bad C R repR Q m hinv hrepRLen hb

/-! ## `Tagg` multi-key sampling and single-step hazard bound -/

/-- Pure-table projection of `Ps.mapM (fun P' => redQueryHaggProb (L, P'))`. -/
noncomputable def sampleHaggList (L : List E) :
    List E → List (HaggDom E × ZMod n) → ProbComp (List (HaggDom E × ZMod n))
  | [], hagg => pure hagg
  | P :: Ps, hagg =>
    match hagg.find? (fun p => decide (p.1 = (L, P))) with
    | some _ => sampleHaggList L Ps hagg
    | none => do
      let v ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
      sampleHaggList L Ps (((L, P), v) :: hagg)

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem mapM_redQueryHaggProb_hagg_eq (L : List E) :
    ∀ (Ps : List E) (st : RedState n E X M),
      (fun p => p.2.hagg) <$>
          (Ps.mapM fun P' => redQueryHaggProb (n := n) (L, P')).run st =
        sampleHaggList (n := n) L Ps st.hagg
  | [], st => by simp [sampleHaggList]
  | P :: Ps, st => by
    simp only [List.mapM_cons, StateT.run_bind, map_bind, sampleHaggList]
    rw [redQueryHaggProb]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    cases hfind : st.hagg.find? (fun p => decide (p.1 = (L, P))) with
    | some pv =>
      simp only [StateT.run_pure, pure_bind]
      simpa [bind_pure_comp] using mapM_redQueryHaggProb_hagg_eq L Ps st
    | none =>
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, pure_bind, StateT.run_pure, bind_assoc]
      apply bind_congr
      intro v
      simpa [bind_pure_comp] using
        mapM_redQueryHaggProb_hagg_eq L Ps { st with hagg := ((L, P), v) :: st.hagg }

/-- Overwrite the scalar stored at `dom0` across `hagg`. -/
def replaceVal (dom0 : HaggDom E) (v : ZMod n)
    (hagg : List (HaggDom E × ZMod n)) : List (HaggDom E × ZMod n) :=
  hagg.map fun p => if p.1 = dom0 then (p.1, v) else p

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem find?_replaceVal (dom0 d : HaggDom E) (v : ZMod n) :
    ∀ (hagg : List (HaggDom E × ZMod n)),
      (replaceVal dom0 v hagg).find? (fun p => decide (p.1 = d)) =
        (hagg.find? (fun p => decide (p.1 = d))).map
          (fun p => if p.1 = dom0 then (p.1, v) else p)
  | hagg => by
    have hfun : ((fun p : HaggDom E × ZMod n => decide (p.1 = d)) ∘
        (fun p : HaggDom E × ZMod n => if p.1 = dom0 then (p.1, v) else p)) =
        fun p => decide (p.1 = d) := by
      funext p
      by_cases h : p.1 = dom0 <;> simp [h]
    unfold replaceVal
    rw [List.find?_map, hfun]

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem sampleHaggList_mem_fst {L : List E} {dom0 : HaggDom E} :
    ∀ (Ps : List E) {hagg hagg' : List (HaggDom E × ZMod n)},
      dom0 ∈ hagg.map Prod.fst →
      hagg' ∈ support (sampleHaggList (n := n) L Ps hagg) →
      dom0 ∈ hagg'.map Prod.fst
  | [], hagg, hagg', hmem, hsup => by
    simp only [sampleHaggList, support_pure, Set.mem_singleton_iff] at hsup
    exact hsup ▸ hmem
  | P :: Ps, hagg, hagg', hmem, hsup => by
    unfold sampleHaggList at hsup
    cases hfind : hagg.find? (fun p => decide (p.1 = (L, P))) with
    | some _ =>
      rw [hfind] at hsup
      exact sampleHaggList_mem_fst Ps hmem hsup
    | none =>
      rw [hfind, mem_support_bind_iff] at hsup
      obtain ⟨v, _, hsup'⟩ := hsup
      exact sampleHaggList_mem_fst Ps (hagg := ((L, P), v) :: hagg)
        (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hmem) hsup'

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem sampleHaggList_replaceVal (L : List E) (dom0 : HaggDom E) (v : ZMod n) :
    ∀ (Ps : List E) (hagg : List (HaggDom E × ZMod n)),
      dom0 ∈ hagg.map Prod.fst →
      replaceVal dom0 v <$> sampleHaggList (n := n) L Ps hagg =
        sampleHaggList (n := n) L Ps (replaceVal dom0 v hagg)
  | [], hagg, _ => by simp [sampleHaggList]
  | P :: Ps, hagg, hmem => by
    simp only [sampleHaggList, find?_replaceVal]
    cases hfind : hagg.find? (fun p => decide (p.1 = (L, P))) with
    | some pv =>
      simp only [Option.map_some]
      exact sampleHaggList_replaceVal L dom0 v Ps hagg hmem
    | none =>
      simp only [Option.map_none, map_bind]
      apply bind_congr
      intro w
      have hne : (L, P) ≠ dom0 := by
        intro heq
        rw [← heq, List.mem_map] at hmem
        obtain ⟨q, hqMem, hqEq⟩ := hmem
        exact List.find?_eq_none.mp hfind q hqMem (decide_eq_true hqEq)
      have hcons : replaceVal dom0 v (((L, P), w) :: hagg) =
          ((L, P), w) :: replaceVal dom0 v hagg := by
        simp [replaceVal, hne]
      rw [← hcons]
      exact sampleHaggList_replaceVal L dom0 v Ps (((L, P), w) :: hagg)
        (List.mem_cons_of_mem _ hmem)

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
private theorem aggCoefOf_replaceVal (L : List E) (Pstar : E) (aStar : ZMod n)
    (hagg : List (HaggDom E × ZMod n))
    (hmem : (L, Pstar) ∈ hagg.map Prod.fst) (P : E) :
    aggCoefOf (replaceVal (L, Pstar) aStar hagg) L P =
      if P = Pstar then aStar else aggCoefOf hagg L P := by
  unfold aggCoefOf
  rw [find?_replaceVal]
  by_cases hP : P = Pstar
  · subst hP
    rw [List.mem_map] at hmem
    obtain ⟨q, hqMem, hqEq⟩ := hmem
    cases hf : hagg.find? (fun p => decide (p.1 = (L, P))) with
    | none =>
      exact absurd (decide_eq_true hqEq) (List.find?_eq_none.mp hf q hqMem)
    | some pv =>
      have hpvEq : pv.1 = (L, P) :=
        of_decide_eq_true (List.find?_some (p := fun p : HaggDom E × ZMod n =>
          decide (p.1 = (L, P))) hf)
      simp [hpvEq]
  · cases hf : hagg.find? (fun p => decide (p.1 = (L, P))) with
    | none => simp [hP]
    | some pv =>
      have hpvEq : pv.1 = (L, P) :=
        of_decide_eq_true (List.find?_some (p := fun p : HaggDom E × ZMod n =>
          decide (p.1 = (L, P))) hf)
      have hne : pv.1 ≠ (L, Pstar) := by
        rw [hpvEq]; intro h; exact hP (Prod.mk.inj h).2
      simp [hP, hne]

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
/-- Isolate the uniform scalar `aStar` assigned to a fresh key `Pstar ∈ Ps` and
condition on all other keys' assignments. -/
theorem sampleHaggList_bad_le (L : List E) (Pstar : E)
    (pred : (E → ZMod n) → Bool) (c : ENNReal)
    (hbound : ∀ baseFn : E → ZMod n,
      Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
        pred (fun P => if P = Pstar then aStar else baseFn P) = true] ≤ c) :
    ∀ (Ps : List E) (hagg : List (HaggDom E × ZMod n)),
      Pstar ∈ Ps →
      (L, Pstar) ∉ hagg.map Prod.fst →
      Pr{let hagg' ← sampleHaggList (n := n) L Ps hagg}[
        pred (aggCoefOf hagg' L) = true] ≤ c
  | [], _, hmem, _ => by cases hmem
  | P :: Ps, hagg, hmem, hnotMem => by
    unfold sampleHaggList
    by_cases hPP : P = Pstar
    · subst hPP
      have hnone : hagg.find? (fun p => decide (p.1 = (L, P))) = none := by
        rw [List.find?_eq_none]
        intro q hq heq
        rw [decide_eq_true_eq] at heq
        exact hnotMem (List.mem_map.mpr ⟨q, hq, heq⟩)
      rw [hnone]
      have hrep0 : ∀ aStar : ZMod n,
          (((L, P), aStar) :: hagg) =
            replaceVal (L, P) aStar (((L, P), 0) :: hagg) := by
        intro aStar
        have hmap : hagg.map (fun p : HaggDom E × ZMod n =>
            if p.1 = (L, P) then (p.1, aStar) else p) = hagg := by
          conv_rhs => rw [← List.map_id hagg]
          apply List.map_congr_left
          intro q hq
          have hne : q.1 ≠ (L, P) := fun heq => hnotMem (List.mem_map.mpr ⟨q, hq, heq⟩)
          simp [hne]
        simp [replaceVal, hmap]
      have hlhsEq :
          (do
            let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
            sampleHaggList (n := n) L Ps (((L, P), aStar) :: hagg)) =
          (do
            let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
            let hagg0' ← sampleHaggList (n := n) L Ps (((L, P), 0) :: hagg)
            pure (replaceVal (L, P) aStar hagg0')) := by
        apply bind_congr
        intro aStar
        rw [hrep0 aStar, ← sampleHaggList_replaceVal L (L, P) aStar Ps
          (((L, P), 0) :: hagg) List.mem_cons_self, bind_pure_comp]
      change prEvent ((fun hagg' => pred (aggCoefOf hagg' L) = true) <$> _) ≤ c
      rw [hlhsEq, prEvent_bind_comm]
      refine prEvent_bind_le_const _ _ _ c fun hagg0' hsup0 => ?_
      have hmem0' : (L, P) ∈ hagg0'.map Prod.fst :=
        sampleHaggList_mem_fst Ps List.mem_cons_self hsup0
      have hcongr :
          Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
            pred (aggCoefOf (replaceVal (L, P) aStar hagg0') L) = true] =
          Pr{let aStar ← ($ᵗ (ZMod n) : ProbComp (ZMod n))}[
            pred (fun Q => if Q = P then aStar else aggCoefOf hagg0' L Q) = true] := by
        refine prEvent_congr _ _ _ fun aStar => ?_
        have hfn : aggCoefOf (replaceVal (L, P) aStar hagg0') L =
            fun Q => if Q = P then aStar else aggCoefOf hagg0' L Q := by
          funext Q
          exact aggCoefOf_replaceVal L P aStar hagg0' hmem0' Q
        rw [hfn]
      simp only [bind_pure_comp, prEvent_map]
      rw [hcongr]
      exact hbound (aggCoefOf hagg0' L)
    · have hmemTl : Pstar ∈ Ps := (List.mem_cons.mp hmem).resolve_left (fun h => hPP h.symm)
      cases hfind : hagg.find? (fun p => decide (p.1 = (L, P))) with
      | some _ =>
        exact sampleHaggList_bad_le L Pstar pred c hbound Ps hagg hmemTl hnotMem
      | none =>
        refine prEvent_bind_le_const _ _ _ c fun v _ => ?_
        have hnotMem' : (L, Pstar) ∉ (((L, P), v) :: hagg).map Prod.fst := by
          rw [List.map_cons, List.mem_cons]
          rintro (heq | hm)
          · exact hPP (Prod.mk.inj heq).2.symm
          · exact hnotMem hm
        exact sampleHaggList_bad_le L Pstar pred c hbound Ps (((L, P), v) :: hagg)
          hmemTl hnotMem'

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
private theorem repQOf_pk1_coords (len : ℕ) (hlenPos : 0 < len) (pk1 : E)
    (L : List E) (rL : List (AlgRep (ZMod n))) (baseFn : E → ZMod n)
    (aStar : ZMod n) :
    let fn := fun v (P : E) => if P = pk1 then v else baseFn P
    let repA := Guards.repQOf len pk1 L rL (L.map (fn aStar))
    let rep0 := Guards.repQOf len pk1 L rL (L.map (fn 0))
    (∀ i, 0 < i → i < len → repA.coeff i = rep0.coeff i) ∧
      repA.coeff 0 = (L.count pk1 : ZMod n) * aStar + rep0.coeff 0 := by
  intro fn repA rep0
  constructor
  · intro i hiPos hiLt
    dsimp only [repA, rep0, Guards.repQOf]
    rw [AGM.linComb_coeff _ _ _ i hiLt, AGM.linComb_coeff _ _ _ i hiLt]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.length_zipWith, List.length_map, List.length_range, min_self] at hk1
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    unfold Guards.canonKeyRep
    by_cases hLk : (L[k]?).getD 0 = pk1
    · have hunit0 : (AlgRep.unit (n := n) len 0).coeff i = 0 := by
        unfold AlgRep.coeff AlgRep.unit
        simp [hiLt, Nat.ne_of_gt hiPos]
      simp [hLk, hunit0]
    · have hLkNe : L[k] ≠ pk1 := by simpa [hk1] using hLk
      simp [hLk, fn, hLkNe]
  · dsimp only [repA, rep0, Guards.repQOf]
    rw [AGM.linComb_coeff _ _ _ 0 hlenPos, AGM.linComb_coeff _ _ _ 0 hlenPos]
    have hunit00 : (AlgRep.unit (n := n) len 0).coeff 0 = 1 := by
      unfold AlgRep.coeff AlgRep.unit
      simp [hlenPos]
    have hzipEq : ∀ (v : ZMod n),
        List.zipWith (fun a (r : AlgRep (ZMod n)) => a * r.coeff 0) (L.map (fn v))
          ((List.range L.length).map (Guards.canonKeyRep len pk1 L rL)) =
        (List.range L.length).map (fun k =>
          if L[k]? = some pk1 then v
          else baseFn ((L[k]?).getD 0) *
            ((rL[k]?).getD (AlgRep.zero len)).coeff 0) := by
      intro v
      apply List.ext_getElem (by simp)
      intro k hk1 _
      simp only [List.length_zipWith, List.length_map, List.length_range, min_self] at hk1
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getElem?_eq_getElem hk1, Option.getD_some, Option.some.injEq]
      unfold Guards.canonKeyRep
      simp only [List.getElem?_eq_getElem hk1, Option.getD_some]
      by_cases hLk : L[k] = pk1
      · simp [hLk, fn, hunit00]
      · simp [hLk, fn]
    rw [hzipEq aStar, hzipEq 0]
    have hsplit :
        ((List.range L.length).map (fun k =>
          if L[k]? = some pk1 then aStar
          else baseFn ((L[k]?).getD 0) *
            ((rL[k]?).getD (AlgRep.zero len)).coeff 0)).sum =
        ((List.range L.length).map (fun k =>
          if L[k]? = some pk1 then aStar else 0)).sum +
        ((List.range L.length).map (fun k =>
          if L[k]? = some pk1 then (0 : ZMod n)
          else baseFn ((L[k]?).getD 0) *
            ((rL[k]?).getD (AlgRep.zero len)).coeff 0)).sum := by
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

/-- Single-step hazard bound for `ensureKeyListProb`: at most
`(2 * (taggs.length + tnons.length + tsigs.length) + 1) / n`. -/
theorem ensureKeyListProb_bad {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (L : List E) (rL : List (AlgRep (ZMod n)))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLlt : L.length < n)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hb : st.bad = false) :
    Pr{let p ← (ensureKeyListProb C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st}[
        p.2.bad = true] ≤
      ((2 * (st.taggs.length + st.tnons.length + st.tsigs.length) + 1 : ℕ) : ENNReal) *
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
    set predFn : (E → ZMod n) → Bool := fun fn =>
      let coefs := L.map fn
      let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
      let repQ := Guards.repQOf (2 * qS + 1) pk1 L rL coefs
      let formB := Guards.buildLinForm C qS st.taggs st.tnons repQ
      checkTagg C pk1 st.taggs st.tnons st.tsigs st.hsig L Qpt formB
    have hfresh' : decide (L ∉ st.taggs.map (·.L)) = true := decide_eq_true hfreshL
    have hlhsLe :
        Pr{let p ← (ensureKeyListProb C qS pk1 L rL).run st}[p.2.bad = true] ≤
        Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
          predFn (aggCoefOf hagg' L) = true] := by
      unfold ensureKeyListProb
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hfresh', ↓reduceIte,
        StateT.run_set, StateT.run_map, map_pure, StateT.run_pure, bind_pure_comp, bind_assoc,
        map_bind, bind_map_left, Functor.map_map, prEvent_map]
      rw [← mapM_redQueryHaggProb_hagg_eq L L st, prEvent_map]
      refine le_of_eq (prEvent_congr_of_support _ _ _ ?_)
      rintro ⟨coefs, st1⟩ hsup
      obtain ⟨_, _, hcoefsEq, _⟩ :=
        mapM_redQueryHaggProb_spec L L st st1 coefs hinv.hagg_nodup hsup
      subst hcoefsEq
      simp only [predFn, hb, Bool.false_or]
    refine hlhsLe.trans ?_
    set predG1 : (E → ZMod n) → Bool := fun fn =>
      let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L (L.map fn)).sum
      decide (Qpt ≠ 0) &&
        (st.taggs.any (fun tg => decide (tg.Q ≠ 0 ∧ C.x Qpt = C.x tg.Q)) ||
          st.tnons.any (fun tn => decide (C.x Qpt = C.x tn.Q)) ||
          st.tsigs.any (fun ts => decide (C.x Qpt = C.x ts.Q)))
    set predG3 : (E → ZMod n) → Bool := fun fn =>
      let repQ := Guards.repQOf (2 * qS + 1) pk1 L rL (L.map fn)
      let formB := Guards.buildLinForm C qS st.taggs st.tnons repQ
      decide (pk1 ∈ L) && formB.isResolved st.hsig && decide (formB.eval st.hsig = 0)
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
        (2 * (st.taggs.length + st.tnons.length + st.tsigs.length : ℕ) : ENNReal) *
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
        have hdist : ∀ aStar : ZMod n,
            predG1 (fun P => if P = Pstar then aStar else baseFn P) =
              ((st.taggs.any fun tg =>
                  decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                    decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tg.Q)) ||
                (st.tnons.any fun tn =>
                  decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                    decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tn.Q)) ||
                (st.tsigs.any fun ts =>
                  decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                    decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x ts.Q))) →
              True := fun _ _ => trivial
        have hmono : ∀ aStar : ZMod n,
            predG1 (fun P => if P = Pstar then aStar else baseFn P) = true →
            ((st.taggs.any fun tg =>
                decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                  decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tg.Q)) ||
              (st.tnons.any fun tn =>
                decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                  decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tn.Q)) ||
              (st.tsigs.any fun ts =>
                decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
                  decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x ts.Q))) = true := by
          intro aStar h
          dsimp only [predG1] at h
          rw [hdRest aStar] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
            decide_eq_true_eq] at h ⊢
          obtain ⟨hqNz, (⟨tg, htg, _, hxeq⟩ | ⟨tn, htn, hxeq⟩) | ⟨ts, hts, hxeq⟩⟩ := h
          · exact Or.inl (Or.inl ⟨tg, htg, hqNz, hxeq⟩)
          · exact Or.inl (Or.inr ⟨tn, htn, hqNz, hxeq⟩)
          · exact Or.inr ⟨ts, hts, hqNz, hxeq⟩
        let _ := hdist
        refine (prEvent_mono _ _ _ hmono).trans ?_
        refine (prEvent_bool_or_le _ _ _).trans ?_
        refine (add_le_add (prEvent_bool_or_le _ _ _) le_rfl).trans ?_
        have hTg := prEvent_list_any_le ($ᵗ (ZMod n) : ProbComp (ZMod n))
          (fun (tg : TaggEntry n E X M) aStar =>
            decide (C.mulG (mSlope * aStar + dRest) ≠ 0) &&
              decide (C.x (C.mulG (mSlope * aStar + dRest)) = C.x tg.Q))
          (2 * (n : ENNReal)⁻¹) st.taggs
          (fun tg _ => x_collision_le_two_inv C mSlope dRest hmSlope (C.x tg.Q))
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
        refine (add_le_add (add_le_add hTg hTn) hTs).trans ?_
        apply le_of_eq
        push_cast
        ring
      · push_neg at hexP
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
        (n : ENNReal)⁻¹ := by
      by_cases hpkMem : pk1 ∈ L
      · have hcNz : (L.count pk1 : ZMod n) ≠ 0 := natCast_count_ne_zero hpkMem hLlt
        refine sampleHaggList_bad_le L pk1 predG3 _ (fun baseFn => ?_)
          L st.hagg hpkMem (hnoHagg pk1)
        apply prEvent_unif_le_inv
        intro a1 a2 h1 h2
        obtain ⟨hcoords1, hc01⟩ := repQOf_pk1_coords (2 * qS + 1) (by omega)
          pk1 L rL baseFn a1
        obtain ⟨hcoords2, hc02⟩ := repQOf_pk1_coords (2 * qS + 1) (by omega)
          pk1 L rL baseFn a2
        set rep0 := Guards.repQOf (2 * qS + 1) pk1 L rL
          (L.map fun P => if P = pk1 then 0 else baseFn P)
        have hraw : ∀ (v : ZMod n),
            (∀ i, 0 < i → i < 2 * qS + 1 →
              (Guards.repQOf (2 * qS + 1) pk1 L rL
                (L.map fun P => if P = pk1 then v else baseFn P)).coeff i = rep0.coeff i) →
            Guards.rawLinTerms C qS st.taggs st.tnons
              (Guards.repQOf (2 * qS + 1) pk1 L rL
                (L.map fun P => if P = pk1 then v else baseFn P)) =
            Guards.rawLinTerms C qS st.taggs st.tnons rep0 := by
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
      · have hzero : Pr{let hagg' ← sampleHaggList (n := n) L L st.hagg}[
            predG3 (aggCoefOf hagg' L) = true] = 0 := by
          apply prEvent_eq_zero_of_forall_not
          intro hagg'
          simp [predG3, hpkMem]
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
    unfold ensureKeyListProb at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind, mem_support_bind_iff] at hp
    obtain ⟨⟨coefs, st1⟩, hsup, hrest⟩ := hp
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hrest
    subst hrest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbad1⟩ :=
      mapM_redQueryHaggProb_spec L L st st1 coefs hinv.hagg_nodup hsup
    dsimp only at hbad
    rw [hbad1, hb] at hbad
    cases hbad

end StepBounds

end Taproot.MuSig2EUF.Probability
