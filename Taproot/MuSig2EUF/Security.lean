import Taproot.MuSig2EUF.Bridge
import Taproot.MuSig2EUF.Probability

open OracleComp OracleSpec GroupModel.Interaction

/-!
# MuSig2 EUF-CMA security under interactive AOMDL in AGM+ROM (Theorem 2)

Assembles:
1. Exact erasure equivalence (`Bridge.eufAdvantage_eq_runCore`),
2. Deterministic Schur extraction on every accepted non-`bad` execution
   (`Reduction.run_extract`), and
3. Union-bound `O(q³ / n)` hazard bound on `st.bad` (`Probability.runCore_bad_le`),

yielding `euf_cma_aomdl` (Theorem 2 of Nick, Ruffing, Seurin, ePrint 2020/1261,
pp. 29–35).
-/

namespace Taproot.MuSig2EUF.Security

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState interactiveWinsBool
  aomdlInteractiveExperiment interactiveAdvantage AomdlFullSpec queryCh aomdlHandler)
open Reduction Bridge Probability

section Helpers

private theorem prEvent_const_probComp {β : Type} (my : ProbComp β) (p : Prop) :
    prEvent ((fun _ => p) <$> my) = prEvent (pure p : ProbComp Prop) := by
  rw [map_eq_bind_pure_comp]
  exact prEvent_bind_const my (pure p)

/-- If every possible continuation output satisfies `Q` whenever the first draw satisfies `P`,
then `Pr[P]` of the first draw is at most `Pr[Q]` of the final output. -/
private theorem prEvent_le_bind_of_forall_support {α β : Type}
    (mx : ProbComp α) (fy : α → ProbComp β) (P : α → Prop) (Q : β → Prop)
    (h : ∀ a ∈ support mx, P a → ∀ b ∈ support (fy a), Q b) :
    Pr{let a ← mx}[P a] ≤ Pr{let b ← mx >>= fy}[Q b] := by
  have hL : Pr{let a ← mx}[P a] =
      prEvent (mx >>= fun a => (fun _ => P a) <$> fy a) := by
    change prEvent (P <$> mx) = _
    rw [map_eq_bind_pure_comp]
    exact prEvent_bind_congr_of_support mx _ _
      fun a _ => (prEvent_const_probComp (fy a) (P a)).symm
  have hR : Pr{let b ← mx >>= fy}[Q b] = prEvent (mx >>= fun a => Q <$> fy a) := by
    change prEvent (Q <$> (mx >>= fy)) = _
    rw [map_bind]
  rw [hL, hR]
  exact prEvent_bind_mono_of_support mx _ _ fun a ha =>
    prEvent_mono_of_support (fy a) (fun _ => P a) Q fun b hb hPa => h a ha hPa b hb

/-- Splitting an event on a Boolean bad flag. -/
private theorem prEvent_le_and_flag_add {α : Type} (mx : ProbComp α) (p : α → Prop)
    (bad : α → Bool) :
    Pr{let x ← mx}[p x] ≤
      Pr{let x ← mx}[p x ∧ bad x = false] + Pr{let x ← mx}[bad x = true] := by
  refine (prEvent_mono mx p (fun x => (p x ∧ bad x = false) ∨ bad x = true) ?_).trans
    (prEvent_or_le mx _ _)
  intro x hx
  cases hb : bad x
  · exact Or.inl ⟨hx, rfl⟩
  · exact Or.inr rfl

end Helpers

section Main

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

private theorem mem_support_replicate_unif_length :
    ∀ (k : ℕ) (xs : List (ZMod n)),
      xs ∈ support ((List.range k).mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) →
      xs.length = k := by
  have hgen : ∀ (l : List ℕ) (xs : List (ZMod n)),
      xs ∈ support (l.mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) →
      xs.length = l.length := by
    intro l
    induction l with
    | nil =>
      intro xs h
      simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at h
      simp [h]
    | cons _ tl ih =>
      intro xs h
      simp only [List.mapM_cons, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at h
      obtain ⟨x, _, zs, hzs, rfl⟩ := h
      simp [ih zs hzs]
  intro k xs h
  simpa using hgen (List.range k) xs h

/-- Joint output distribution of sampling the `2 * qS + 1` challenge scalars and running
`runCore` under `aomdlHandler C`. -/
noncomputable def coreExp (qS : ℕ) (adv : AlgebraicEufAdversary n E M) :
    ProbComp (((Bool × EufForge n E M) × RedState n E X M) × InteractiveState n) :=
  (List.range (2 * qS + 1)).mapM (fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) >>= fun xs =>
    (simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩

/-- Events on the nested sampling form equal events on `coreExp`. -/
theorem prEvent_coreExp (qS : ℕ) (adv : AlgebraicEufAdversary n E M)
    (P : (((Bool × EufForge n E M) × RedState n E X M) × InteractiveState n) → Prop) :
    Pr{let xs ← (List.range (2 * qS + 1)).mapM
         fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
       let p ← (simulateQ (aomdlHandler C)
         (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[P p] =
      Pr{let p ← coreExp C qS adv}[P p] := by
  unfold coreExp
  simp only [map_bind]

/-- Unfolds `aomdlInteractiveExperiment` on `agmReduction C qS adv` into `coreExp` followed
by `postForgeExtract`. -/
theorem aomdlExperiment_agmReduction_eq (qS : ℕ) (adv : AlgebraicEufAdversary n E M) :
    aomdlInteractiveExperiment C (agmReduction C qS adv) =
      (do
        let z ← coreExp C qS adv
        let p ← (simulateQ (aomdlHandler C)
          (postForgeExtract C qS z.1.1.1 z.1.1.2 z.1.2)).run z.2
        pure (interactiveWinsBool p.2 p.1)) := by
  unfold aomdlInteractiveExperiment agmReduction
  simp only [simulateQ_bind, StateT.run_bind]
  rw [simulate_queryCh_replicate C (2 * qS + 1) InteractiveState.empty]
  simp only [coreExp, bind_map_left, bind_assoc, InteractiveState.empty, List.nil_append]

/-- Every accepted non-`bad` execution of `runCore` succeeds deterministically
in `postForgeExtract`, bounding `Pr[accepted ∧ ¬bad]` by `interactiveAdvantage`. -/
theorem runCore_good_le_interactiveAdvantage (qS : ℕ)
    (adv : AlgebraicEufAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS) :
    Pr{let z ← coreExp C qS adv}[z.1.1.1 = true ∧ z.1.2.bad = false] ≤
      interactiveAdvantage C (agmReduction C qS adv) := by
  unfold interactiveAdvantage
  rw [aomdlExperiment_agmReduction_eq]
  refine prEvent_le_bind_of_forall_support (coreExp C qS adv) _
    (fun z => z.1.1.1 = true ∧ z.1.2.bad = false) (fun b => b = true) ?_
  rintro ⟨⟨⟨accepted, f⟩, st⟩, aomdlSt⟩ hz ⟨hacc, hnb⟩ b hb
  simp only [coreExp, mem_support_bind_iff] at hz
  obtain ⟨xs, hxs, hzMem⟩ := hz
  rw [mem_support_bind_iff] at hb
  obtain ⟨p, hp, hbp⟩ := hb
  simp only [support_pure, Set.mem_singleton_iff] at hbp
  subst hbp
  exact run_extract C adv (mem_support_replicate_unif_length (2 * qS + 1) xs hxs)
    (hS _) hzMem hacc hnb p hp

/-- **Theorem 2 (Nick, Ruffing, Seurin, ePrint 2020/1261, pp. 29–35)**:
concurrent `ν = 2` MuSig2 EUF-CMA security under interactive `(2 * qS)`-AOMDL
in the Algebraic Group Model + Random Oracle Model. -/
theorem euf_cma_aomdl (qS qS' qH : ℕ) (adv : AlgebraicEufAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS)
    (hS' : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignPrimeQuery q = true) qS')
    (hH : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isRoQuery q = true) qH) :
    eufAdvantage C adv.toEufAdversary ≤
      interactiveAdvantage C (agmReduction C qS adv) +
        badBound qS qS' qH n := by
  rw [eufAdvantage_eq_runCore C qS adv hS, prEvent_coreExp]
  have hbad := runCore_bad_le C qS qS' qH adv hS hS' hH
  rw [prEvent_coreExp] at hbad
  exact (prEvent_le_and_flag_add (coreExp C qS adv) (fun z => z.1.1.1 = true)
    (fun z => z.1.2.bad)).trans
    (add_le_add (runCore_good_le_interactiveAdvantage C qS adv hS) hbad)

end Main

end Taproot.MuSig2EUF.Security
