import Taproot.MuSig2EUF.Extraction

/-!
# Bad-event guards (`CheckTagg`, `CheckTnon`, `CheckTsig`) and rank non-degeneracy

Implements the random-oracle bad-event predicates (Figures 9–11 and
Properties P1–P11 of Nick, Ruffing, Seurin, ePrint 2020/1261, adapted to
BIP327 x-only keys and commitments) as a **passive monotonic** `bad : Bool`
flag, together with the timestampless invariant `GuardInv` and the main
deterministic rank theorem `nondeg_of_win_and_not_bad`:

> On every state satisfying `GuardInv` with `bad = false`, any valid
> EUF-CMA forgery yields a non-degenerate Schur system
> `Extraction.NonDeg qS repF* slots`.
-/

namespace Taproot.MuSig2EUF.Guards

open Curve BIP340 MuSig2
open AOMDL (AlgRep)
open Extraction (SessionEq signCoeff forgeRep delta0 deltaSlot NonDeg)

/-! ## Canonical formal affine forms over a lazy random-oracle table -/

section LinForm

variable {D : Type} [DecidableEq D] {n : ℕ}

/-- Formal affine combination `const + ∑_{(d, w) ∈ terms} w · H(d)`. -/
structure LinForm (D : Type) (n : ℕ) where
  const : ZMod n
  terms : List (D × ZMod n)

/-- Read `d` from an association list `tbl` (`0` if absent). -/
def lookupTbl (tbl : List (D × ZMod n)) (d : D) : ZMod n :=
  match tbl.find? (fun q => decide (q.1 = d)) with
  | some (_, v) => v
  | none => 0

/-- Boolean membership of key `d` in `tbl`. -/
def inTbl (tbl : List (D × ZMod n)) (d : D) : Bool :=
  (tbl.find? (fun q => decide (q.1 = d))).isSome

@[simp] theorem inTbl_cons (dNew : D) (vNew : ZMod n)
    (tbl : List (D × ZMod n)) (d : D) :
    inTbl ((dNew, vNew) :: tbl) d = (decide (dNew = d) || inTbl tbl d) := by
  unfold inTbl
  simp only [List.find?_cons]
  by_cases h : dNew = d <;> simp [h]

theorem lookupTbl_cons_eq (dNew : D) (vNew : ZMod n)
    (tbl : List (D × ZMod n)) :
    lookupTbl ((dNew, vNew) :: tbl) dNew = vNew := by
  simp [lookupTbl]

theorem lookupTbl_cons_ne {dNew d : D} (vNew : ZMod n)
    (tbl : List (D × ZMod n)) (hne : dNew ≠ d) :
    lookupTbl ((dNew, vNew) :: tbl) d = lookupTbl tbl d := by
  unfold lookupTbl
  simp [decide_eq_false hne]

theorem inTbl_eq_false_ne {tbl : List (D × ZMod n)} {d1 d2 : D}
    (h1 : inTbl tbl d1 = false) (h2 : inTbl tbl d2 = true) : d1 ≠ d2 := by
  intro heq
  subst heq
  rw [h1] at h2
  cases h2

theorem nodup_find?_eq_some {α : Type} {l : List α}
    {key : α → D} (hnd : (l.map key).Nodup) {x : α} (hx : x ∈ l) :
    l.find? (fun y => decide (key y = key x)) = some x := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hdNot, hndTl⟩ := hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · simp
    · have hne : key hd ≠ key x := by
        intro heq
        exact hdNot (List.mem_map.mpr ⟨x, htl, heq.symm⟩)
      simp [decide_eq_false hne, ih hndTl htl]

namespace LinForm

/-- Well-formedness: distinct keys with strictly nonzero weights. -/
def Wf (F : LinForm D n) : Prop :=
  (F.terms.map Prod.fst).Nodup ∧ ∀ p ∈ F.terms, p.2 ≠ 0

/-- Weight of key `d` in `F.terms` (`0` if absent). -/
def coeffOf (F : LinForm D n) (d : D) : ZMod n :=
  lookupTbl F.terms d

/-- Keys appearing in `F.terms`. -/
def keys (F : LinForm D n) : List D :=
  F.terms.map Prod.fst

/-- All keys in `F.terms` are present in `tbl`. -/
def isResolved (F : LinForm D n) (tbl : List (D × ZMod n)) : Bool :=
  F.terms.all (fun p => inTbl tbl p.1)

/-- Evaluate `F` against `tbl`. -/
def eval (F : LinForm D n) (tbl : List (D × ZMod n)) : ZMod n :=
  F.const + (F.terms.map (fun p => p.2 * lookupTbl tbl p.1)).sum

/-- Bad-event predicate when a fresh `(dNew, eNew)` is prepended to `tbl`:
`F` was unresolved, becomes resolved, and evaluates to `0`. -/
def justResolvedZero (F : LinForm D n) (tbl : List (D × ZMod n))
    (dNew : D) (eNew : ZMod n) : Bool :=
  (!F.isResolved tbl) && F.isResolved ((dNew, eNew) :: tbl) &&
    decide (F.eval ((dNew, eNew) :: tbl) = 0)

/-- Insert `(d, w)` into a canonical `terms` list, merging duplicate keys and
dropping zero weights. -/
def insertTerm (d : D) (w : ZMod n) : List (D × ZMod n) → List (D × ZMod n)
  | [] => if w = 0 then [] else [(d, w)]
  | (d', w') :: rest =>
    if d = d' then
      if w + w' = 0 then rest else (d', w + w') :: rest
    else
      (d', w') :: insertTerm d w rest

private theorem mem_fst_insertTerm {d x : D} {w : ZMod n}
    {ts : List (D × ZMod n)}
    (hx : x ∈ (insertTerm d w ts).map Prod.fst) :
    x = d ∨ x ∈ ts.map Prod.fst := by
  induction ts with
  | nil =>
    unfold insertTerm at hx
    by_cases hw : w = 0
    · simp [hw] at hx
    · simp only [hw, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      exact Or.inl hx
  | cons p rest ih =>
    rcases p with ⟨d', w'⟩
    unfold insertTerm at hx
    by_cases hd : d = d'
    · subst hd
      by_cases hsum : w + w' = 0
      · simp only [↓reduceIte, hsum] at hx
        exact Or.inr (List.mem_cons_of_mem _ hx)
      · simp only [↓reduceIte, hsum, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
    · simp only [hd, ↓reduceIte, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Or.inr List.mem_cons_self
      · rcases ih hmem with rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hr)

theorem insertTerm_wf (d : D) (w : ZMod n) (ts : List (D × ZMod n))
    (hnd : (ts.map Prod.fst).Nodup) (hnz : ∀ p ∈ ts, p.2 ≠ 0) :
    ((insertTerm d w ts).map Prod.fst).Nodup ∧
      ∀ p ∈ insertTerm d w ts, p.2 ≠ 0 := by
  induction ts with
  | nil =>
    unfold insertTerm
    by_cases hw : w = 0 <;> simp [hw]
  | cons hd tl ih =>
    rcases hd with ⟨d', w'⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hdNotMem, hndTl⟩ := hnd
    have hnzTl : ∀ p ∈ tl, p.2 ≠ 0 :=
      fun p hp => hnz p (List.mem_cons_of_mem _ hp)
    unfold insertTerm
    by_cases hdd : d = d'
    · subst hdd
      simp only [↓reduceIte]
      by_cases hs : w + w' = 0
      · simp only [hs, ↓reduceIte]
        exact ⟨hndTl, hnzTl⟩
      · simp only [hs, ↓reduceIte]
        refine ⟨by simp [hdNotMem, hndTl], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hs
        · exact hnzTl p hmem
    · simp only [hdd, ↓reduceIte, List.map_cons, List.nodup_cons]
      obtain ⟨ihNd, ihNz⟩ := ih hndTl hnzTl
      refine ⟨⟨?_, ihNd⟩, ?_⟩
      · intro hmem
        rcases mem_fst_insertTerm hmem with heq | htl
        · exact hdd heq.symm
        · exact hdNotMem htl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hnz (d', w') List.mem_cons_self
        · exact ihNz p hmem

theorem insertTerm_sum_eval (d : D) (w : ZMod n) (ts : List (D × ZMod n))
    (tbl : List (D × ZMod n)) :
    ((insertTerm d w ts).map (fun p => p.2 * lookupTbl tbl p.1)).sum =
      w * lookupTbl tbl d + (ts.map (fun p => p.2 * lookupTbl tbl p.1)).sum := by
  induction ts with
  | nil =>
    unfold insertTerm
    by_cases hw : w = 0 <;> simp [hw]
  | cons hd tl ih =>
    rcases hd with ⟨d', w'⟩
    unfold insertTerm
    by_cases hdd : d = d'
    · subst hdd
      by_cases hs : w + w' = 0
      · simp only [↓reduceIte, hs, List.map_cons, List.sum_cons]
        have hlin : w * lookupTbl tbl d + (w' * lookupTbl tbl d +
            (tl.map (fun p => p.2 * lookupTbl tbl p.1)).sum) =
            (w + w') * lookupTbl tbl d +
              (tl.map (fun p => p.2 * lookupTbl tbl p.1)).sum := by ring
        rw [hlin, hs, zero_mul, zero_add]
      · simp only [↓reduceIte, hs, List.map_cons, List.sum_cons]
        ring
    · simp only [hdd, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      ring

theorem insertTerm_lookupTbl (d : D) (w : ZMod n) (ts : List (D × ZMod n))
    (hnd : (ts.map Prod.fst).Nodup) (q : D) :
    lookupTbl (insertTerm d w ts) q =
      (if d = q then w else 0) + lookupTbl ts q := by
  induction ts with
  | nil =>
    unfold insertTerm lookupTbl
    by_cases hw : w = 0 <;> by_cases hq : d = q <;> simp [hw, hq]
  | cons hd tl ih =>
    rcases hd with ⟨d', w'⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hdNotMem, hndTl⟩ := hnd
    unfold insertTerm
    by_cases hdd : d = d'
    · subst hdd
      by_cases hs : w + w' = 0
      · simp only [↓reduceIte, hs]
        by_cases hq : d = q
        · subst hq
          have hnone : tl.find? (fun p => decide (p.1 = d)) = none := by
            rw [List.find?_eq_none]
            intro p hp heq
            rw [decide_eq_true_eq] at heq
            exact hdNotMem (List.mem_map.mpr ⟨p, hp, heq⟩)
          unfold lookupTbl
          simp only [hnone, List.find?_cons, decide_true, ↓reduceIte]
          linear_combination -hs
        · unfold lookupTbl
          simp [hq]
      · simp only [↓reduceIte, hs]
        unfold lookupTbl
        by_cases hq : d = q
        · subst hq; simp
        · simp [hq]
    · simp only [hdd, ↓reduceIte]
      by_cases hq : d' = q
      · subst hq
        unfold lookupTbl
        simp [hdd]
      · have step := ih hndTl
        unfold lookupTbl at step ⊢
        simp [decide_eq_false hq, step]

/-- Canonicalize an arbitrary list of `(d, w)` pairs. -/
def canonTerms (raw : List (D × ZMod n)) : List (D × ZMod n) :=
  raw.foldr (fun p acc => insertTerm p.1 p.2 acc) []

theorem canonTerms_wf (raw : List (D × ZMod n)) :
    ((canonTerms raw).map Prod.fst).Nodup ∧
      ∀ p ∈ canonTerms raw, p.2 ≠ 0 := by
  induction raw with
  | nil => simp [canonTerms]
  | cons p ps ih =>
    exact insertTerm_wf p.1 p.2 (canonTerms ps) ih.1 ih.2

theorem canonTerms_sum_eval (raw : List (D × ZMod n))
    (tbl : List (D × ZMod n)) :
    ((canonTerms raw).map (fun p => p.2 * lookupTbl tbl p.1)).sum =
      (raw.map (fun p => p.2 * lookupTbl tbl p.1)).sum := by
  induction raw with
  | nil => simp [canonTerms]
  | cons p ps ih =>
    simp only [canonTerms, List.foldr_cons, List.map_cons, List.sum_cons]
    rw [insertTerm_sum_eval, ← canonTerms, ih]

theorem mem_keys_canonTerms_sub {raw : List (D × ZMod n)} {d : D}
    (hd : d ∈ (canonTerms raw).map Prod.fst) :
    d ∈ raw.map Prod.fst := by
  induction raw with
  | nil => simp [canonTerms] at hd
  | cons p ps ih =>
    simp only [canonTerms, List.foldr_cons] at hd
    rcases mem_fst_insertTerm hd with rfl | hrest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hrest)

/-- Construct a canonical `LinForm` from `const` and raw terms. -/
def mkCanon (const : ZMod n) (raw : List (D × ZMod n)) : LinForm D n :=
  ⟨const, canonTerms raw⟩

theorem mkCanon_wf (const : ZMod n) (raw : List (D × ZMod n)) :
    (mkCanon const raw).Wf :=
  canonTerms_wf raw

theorem mkCanon_eval (const : ZMod n) (raw : List (D × ZMod n))
    (tbl : List (D × ZMod n)) :
    (mkCanon const raw).eval tbl =
      const + (raw.map (fun p => p.2 * lookupTbl tbl p.1)).sum := by
  simp [mkCanon, eval, canonTerms_sum_eval]

theorem mkCanon_isResolved_of_raw (const : ZMod n) (raw : List (D × ZMod n))
    (tbl : List (D × ZMod n))
    (hraw : ∀ p ∈ raw, inTbl tbl p.1 = true) :
    (mkCanon const raw).isResolved tbl = true := by
  simp only [mkCanon, isResolved, List.all_eq_true]
  intro p hp
  have hmem := mem_keys_canonTerms_sub (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [List.mem_map] at hmem
  obtain ⟨q, hqMem, hqEq⟩ := hmem
  rw [← hqEq]
  exact hraw q hqMem

theorem mkCanon_not_mem_keys_of_raw (const : ZMod n) (raw : List (D × ZMod n))
    {d : D} (hraw : ∀ p ∈ raw, p.1 ≠ d) :
    d ∉ (mkCanon const raw).keys := by
  intro hd
  have hmem := mem_keys_canonTerms_sub hd
  rw [List.mem_map] at hmem
  obtain ⟨p, hp, hpeq⟩ := hmem
  exact hraw p hp hpeq

/-- Affine combination `a · F₁ + b · F₂` of two `LinForm`s. -/
def scaleAdd (a : ZMod n) (F1 : LinForm D n)
    (b : ZMod n) (F2 : LinForm D n) : LinForm D n :=
  mkCanon (a * F1.const + b * F2.const)
    (F1.terms.map (fun p => (p.1, a * p.2)) ++
      F2.terms.map (fun p => (p.1, b * p.2)))

theorem scaleAdd_wf (a : ZMod n) (F1 : LinForm D n)
    (b : ZMod n) (F2 : LinForm D n) :
    (scaleAdd a F1 b F2).Wf :=
  mkCanon_wf _ _

theorem scaleAdd_eval (a : ZMod n) (F1 : LinForm D n)
    (b : ZMod n) (F2 : LinForm D n) (tbl : List (D × ZMod n)) :
    (scaleAdd a F1 b F2).eval tbl = a * F1.eval tbl + b * F2.eval tbl := by
  rw [scaleAdd, mkCanon_eval, List.map_append, List.sum_append,
    List.map_map, List.map_map]
  have hmul : ∀ (ts : List (D × ZMod n)) (c : ZMod n),
      (ts.map (fun p => (c * p.2) * lookupTbl tbl p.1)).sum =
        c * (ts.map (fun p => p.2 * lookupTbl tbl p.1)).sum := by
    intro ts c
    induction ts with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      ring
  have h1 := hmul F1.terms a
  have h2 := hmul F2.terms b
  dsimp only [Function.comp_def]
  rw [h1, h2]
  unfold eval
  ring

theorem scaleAdd_coeffOf {a : ZMod n} {F1 : LinForm D n}
    {b : ZMod n} {F2 : LinForm D n}
    (h1 : F1.Wf) (h2 : F2.Wf) (d : D) :
    (scaleAdd a F1 b F2).coeffOf d = a * F1.coeffOf d + b * F2.coeffOf d := by
  have hfold : ∀ raw : List (D × ZMod n),
      lookupTbl (canonTerms raw) d =
        ((raw.filter (fun p => decide (p.1 = d))).map Prod.snd).sum := by
    intro raw
    induction raw with
    | nil => simp [canonTerms, lookupTbl]
    | cons p ps ih =>
      have hcs : canonTerms (p :: ps) = insertTerm p.1 p.2 (canonTerms ps) := rfl
      rw [hcs, insertTerm_lookupTbl p.1 p.2 (canonTerms ps) (canonTerms_wf ps).1 d,
        ih, List.filter_cons]
      by_cases hpd : p.1 = d <;> simp [hpd]
  have hnodup : ∀ (ts : List (D × ZMod n)) (c : ZMod n),
      (ts.map Prod.fst).Nodup →
      (((ts.map (fun p => (p.1, c * p.2))).filter
          (fun p => decide (p.1 = d))).map Prod.snd).sum =
        c * lookupTbl ts d := by
    intro ts c hnd
    induction ts with
    | nil => simp [lookupTbl]
    | cons hd tl ih =>
      rcases hd with ⟨d', w'⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hdNot, hndTl⟩ := hnd
      simp only [List.map_cons, List.filter_cons]
      by_cases hdd : d' = d
      · subst hdd
        have hnone : (tl.map (fun p => (p.1, c * p.2))).filter
            (fun p => decide (p.1 = d')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq heq
          rw [decide_eq_true_eq] at heq
          rw [List.mem_map] at hq
          obtain ⟨r, hr, rfl⟩ := hq
          exact hdNot (List.mem_map.mpr ⟨r, hr, heq⟩)
        unfold lookupTbl
        simp [hnone]
      · have step := ih hndTl
        unfold lookupTbl at step ⊢
        simp [hdd, step]
  unfold scaleAdd coeffOf mkCanon
  dsimp only
  rw [hfold, List.filter_append, List.map_append, List.sum_append,
    hnodup F1.terms a h1.1, hnodup F2.terms b h2.1]

theorem scaleAdd_not_mem_keys {a : ZMod n} {F1 : LinForm D n}
    {b : ZMod n} {F2 : LinForm D n} {d : D}
    (h1 : d ∉ F1.keys) (h2 : d ∉ F2.keys) :
    d ∉ (scaleAdd a F1 b F2).keys := by
  apply mkCanon_not_mem_keys_of_raw
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · rw [List.mem_map] at hp1
    obtain ⟨q, hq, rfl⟩ := hp1
    dsimp only
    intro heq
    exact h1 (List.mem_map.mpr ⟨q, hq, heq⟩)
  · rw [List.mem_map] at hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    dsimp only
    intro heq
    exact h2 (List.mem_map.mpr ⟨q, hq, heq⟩)

theorem scaleAdd_isResolved_of_both {a : ZMod n} {F1 : LinForm D n}
    {b : ZMod n} {F2 : LinForm D n} {tbl : List (D × ZMod n)}
    (h1 : F1.isResolved tbl = true) (h2 : F2.isResolved tbl = true) :
    (scaleAdd a F1 b F2).isResolved tbl = true := by
  apply mkCanon_isResolved_of_raw
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · rw [List.mem_map] at hp1
    obtain ⟨q, hq, rfl⟩ := hp1
    unfold isResolved at h1
    rw [List.all_eq_true] at h1
    exact h1 q hq
  · rw [List.mem_map] at hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    unfold isResolved at h2
    rw [List.all_eq_true] at h2
    exact h2 q hq

theorem mem_terms_of_coeffOf_ne_zero {F : LinForm D n} {d : D}
    (h : F.coeffOf d ≠ 0) : (d, F.coeffOf d) ∈ F.terms := by
  unfold coeffOf lookupTbl at h ⊢
  cases hf : F.terms.find? (fun q => decide (q.1 = d)) with
  | none => exfalso; apply h; simp [hf]
  | some p =>
    rcases p with ⟨d', w'⟩
    have hmem := List.mem_of_find?_eq_some hf
    have heq := of_decide_eq_true
      (List.find?_some (p := fun (q : D × ZMod n) => decide (q.1 = d)) hf)
    dsimp only at heq ⊢
    subst heq
    exact hmem

theorem coeffOf_eq_of_mem {F : LinForm D n} (hwf : F.Wf) {d : D} {w : ZMod n}
    (hmem : (d, w) ∈ F.terms) : F.coeffOf d = w := by
  unfold coeffOf lookupTbl
  have hf := nodup_find?_eq_some (key := Prod.fst) hwf.1 hmem
  simp [hf]

theorem coeffOf_eq_zero_of_not_mem_keys {F : LinForm D n} {d : D}
    (hnot : d ∉ F.keys) : F.coeffOf d = 0 := by
  by_contra hnz
  have hm := mem_terms_of_coeffOf_ne_zero hnz
  exact hnot (List.mem_map.mpr ⟨(d, F.coeffOf d), hm, rfl⟩)

/-- Key invariant preservation when a fresh `(dNew, eNew)` (`inTbl tbl dNew = false`)
is prepended and `justResolvedZero` does not fire. -/
theorem eval_ne_zero_cons {F : LinForm D n} {tbl : List (D × ZMod n)}
    {dNew : D} {eNew : ZMod n}
    (hinv : F.isResolved tbl = true → F.eval tbl ≠ 0)
    (hfresh : inTbl tbl dNew = false)
    (hnotBad : F.justResolvedZero tbl dNew eNew = false)
    (hres' : F.isResolved ((dNew, eNew) :: tbl) = true) :
    F.eval ((dNew, eNew) :: tbl) ≠ 0 := by
  by_cases hres : F.isResolved tbl = true
  · have heq : F.eval ((dNew, eNew) :: tbl) = F.eval tbl := by
      unfold eval
      congr 2
      apply List.map_congr_left
      intro p hp
      have hpIn : inTbl tbl p.1 = true := by
        unfold isResolved at hres
        rw [List.all_eq_true] at hres
        exact hres p hp
      rw [lookupTbl_cons_ne eNew tbl (inTbl_eq_false_ne hfresh hpIn)]
    rw [heq]
    exact hinv hres
  · have hresF : F.isResolved tbl = false := Bool.eq_false_iff.mpr hres
    unfold justResolvedZero at hnotBad
    simp only [hresF, Bool.not_false, hres', Bool.true_and,
      decide_eq_false_iff_not] at hnotBad
    exact hnotBad

/-- Evaluation is unchanged on keys outside `F.keys`. -/
theorem eval_cons_of_not_mem_keys {F : LinForm D n} {tbl : List (D × ZMod n)}
    {dNew : D} {eNew : ZMod n} (hnot : dNew ∉ F.keys) :
    F.eval ((dNew, eNew) :: tbl) = F.eval tbl := by
  unfold eval
  congr 2
  apply List.map_congr_left
  intro p hp
  have hne : dNew ≠ p.1 := by
    intro heq
    exact hnot (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
  rw [lookupTbl_cons_ne eNew tbl hne]

theorem isResolved_cons_of_not_mem_keys {F : LinForm D n}
    {tbl : List (D × ZMod n)} {dNew : D} {eNew : ZMod n}
    (hnot : dNew ∉ F.keys) :
    F.isResolved ((dNew, eNew) :: tbl) = F.isResolved tbl := by
  unfold isResolved
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro hall p hp
  · have h := hall p hp
    have hne : dNew ≠ p.1 := fun heq => hnot (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
    simpa [hne] using h
  · have h := hall p hp
    simp [h]

/-- **Single-step hazard structure of `justResolvedZero`**:
on a well-formed `F` and fresh `dNew`, `justResolvedZero` can only hold when
`F.coeffOf dNew ≠ 0` and `F.coeffOf dNew * eNew + F.eval ((dNew, 0) :: tbl) = 0`. -/
theorem justResolvedZero_affine {F : LinForm D n} {tbl : List (D × ZMod n)}
    {dNew : D} {eNew : ZMod n}
    (hwf : F.Wf) (hbad : F.justResolvedZero tbl dNew eNew = true) :
    F.coeffOf dNew ≠ 0 ∧
      F.coeffOf dNew * eNew + F.eval ((dNew, 0) :: tbl) = 0 := by
  unfold justResolvedZero at hbad
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hbad
  obtain ⟨⟨hunres, hres'⟩, heval0⟩ := hbad
  have hexUnres : ∃ p ∈ F.terms, inTbl tbl p.1 = false := by
    unfold isResolved at hunres
    rw [List.all_eq_false] at hunres
    obtain ⟨p, hp, hnp⟩ := hunres
    exact ⟨p, hp, Bool.eq_false_iff.mpr hnp⟩
  obtain ⟨p0, hp0Mem, hp0Unres⟩ := hexUnres
  have hp0In' : inTbl ((dNew, eNew) :: tbl) p0.1 = true := by
    unfold isResolved at hres'
    rw [List.all_eq_true] at hres'
    exact hres' p0 hp0Mem
  rw [inTbl_cons, hp0Unres, Bool.or_false, decide_eq_true_eq] at hp0In'
  rcases p0 with ⟨d0, w0⟩
  dsimp only at hp0In'
  subst hp0In'
  have hw0 : w0 ≠ 0 := hwf.2 (dNew, w0) hp0Mem
  have hcoeff : F.coeffOf dNew = w0 := coeffOf_eq_of_mem hwf hp0Mem
  have hdiff : F.eval ((dNew, eNew) :: tbl) =
      w0 * eNew + F.eval ((dNew, 0) :: tbl) := by
    unfold eval
    have hts : ∀ ts : List (D × ZMod n),
        (ts.map Prod.fst).Nodup → (dNew, w0) ∈ ts →
        (ts.map (fun p => p.2 * lookupTbl ((dNew, eNew) :: tbl) p.1)).sum =
          w0 * eNew +
            (ts.map (fun p => p.2 * lookupTbl ((dNew, 0) :: tbl) p.1)).sum := by
      intro ts hndTs hmemTs
      induction ts with
      | nil => cases hmemTs
      | cons hd tl ih =>
        rcases hd with ⟨d', w'⟩
        rw [List.map_cons, List.nodup_cons] at hndTs
        obtain ⟨hdNot, hndTl⟩ := hndTs
        rcases List.mem_cons.mp hmemTs with heq | htl
        · injection heq with h1 h2
          subst h1 h2
          simp only [List.map_cons, List.sum_cons, lookupTbl_cons_eq, mul_zero,
             zero_add]
          have hrest :
              (tl.map (fun p => p.2 * lookupTbl ((dNew, eNew) :: tbl) p.1)).sum =
              (tl.map (fun p => p.2 * lookupTbl ((dNew, 0) :: tbl) p.1)).sum := by
            congr 1
            apply List.map_congr_left
            intro q hq
            have hne : dNew ≠ q.1 := by
              intro h1
              exact hdNot (List.mem_map.mpr ⟨q, hq, h1.symm⟩)
            rw [lookupTbl_cons_ne eNew tbl hne, lookupTbl_cons_ne 0 tbl hne]
          rw [hrest]
        · have hne : dNew ≠ d' := by
            intro h1
            subst h1
            exact hdNot (List.mem_map.mpr ⟨(dNew, w0), htl, rfl⟩)
          simp only [List.map_cons, List.sum_cons,
            lookupTbl_cons_ne eNew tbl hne, lookupTbl_cons_ne 0 tbl hne,
            ih hndTl htl]
          ring
    rw [hts F.terms hwf.1 hp0Mem]
    ring
  rw [hcoeff]
  refine ⟨hw0, ?_⟩
  rw [← hdiff]
  exact heval0

end LinForm

end LinForm

/-! ## Annotated RO entries, `buildLinForm`, and passive bad-event checks -/

section Guards

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

instance : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩

/-- Cached key-aggregation entry for `< n` key list `L`. -/
structure TaggEntry (n : ℕ) (E X M : Type) where
  L : List E
  Q : E
  repQ : AlgRep (ZMod n)
  aHonest : ZMod n
  formB : LinForm (HsigDom X M) n

/-- Cached nonce-hash entry on `(R₁, R₂, C.x Q, m)` (`Q ≠ 0`). -/
structure TnonEntry (n : ℕ) (E M : Type) where
  R1 : E
  R2 : E
  Q : E
  m : M
  b : ZMod n

/-- Cached signature-challenge entry on `(C.x R, C.x Q, m)` (`R ≠ 0`, `Q ≠ 0`). -/
structure TsigEntry (n : ℕ) (E X M : Type) where
  dom : HsigDom X M
  R : E
  Q : E
  repR : AlgRep (ZMod n)
  e : ZMod n
  matchedTagg : Option (TaggEntry n E X M)
  formA : LinForm (HsigDom X M) n

/-- Combined `repF` of a `TsigEntry` when `matchedTagg = some tg`. -/
def tsigRepF (ts : TsigEntry n E X M) (tg : TaggEntry n E X M) :
    AlgRep (ZMod n) :=
  forgeRep ts.repR tg.repQ (C.hasEvenY ts.R) ts.e
    (signCoeff (C.hasEvenY tg.Q))

/-- Canonical representation of `L[k]`: uses `unit len 0` whenever `L[k] = pk1`
so `repQ` has exact coordinate `1` on `x₀` and `0` on session nonces for honest
key occurrences. -/
def canonKeyRep (len : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) (k : ℕ) : AlgRep (ZMod n) :=
  if (L[k]?).getD 0 = pk1 then
    AlgRep.unit len 0
  else
    (rL[k]?).getD (AlgRep.zero len)

/-- Canonical aggregate-key representation `∑_k coefs[k] • canonKeyRep k`. -/
def repQOf (len : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) (coefs : List (ZMod n)) : AlgRep (ZMod n) :=
  AGM.linComb len coefs ((List.range L.length).map (canonKeyRep len pk1 L rL))

omit [Fact n.Prime] [DecidableEq X] [DecidableEq M] in
@[simp] theorem repQOf_betas_length (len : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) (coefs : List (ZMod n)) :
    (repQOf len pk1 L rL coefs).betas.length = len :=
  AGM.linComb_betas_length _ _ _

omit [DecidableEq X] [DecidableEq M] in
theorem repQOf_eval (xs : List (ZMod n)) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) (coefs : List (ZMod n))
    (hx0 : C.mulG ((xs[0]?).getD 0) = pk1)
    (hrLen : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero xs.length)).betas.length = xs.length)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero xs.length)).eval C (xs.map C.mulG) =
        (L[k]?).getD 0) :
    (repQOf xs.length pk1 L rL coefs).eval C (xs.map C.mulG) =
      (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum := by
  unfold repQOf
  refine AGM.eval_linComb C xs coefs _ L ?_ (by simp) ?_
  · intro r hr
    rw [List.mem_map] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    unfold canonKeyRep
    by_cases hpk : (L[k]?).getD 0 = pk1
    · simp [hpk]
    · simp only [hpk, ↓reduceIte]
      exact hrLen k (List.mem_range.mp hk)
  · intro k hk
    rw [List.getElem_map, List.getElem_range]
    unfold canonKeyRep
    by_cases hpk : (L[k]?).getD 0 = pk1
    · simp only [hpk, ↓reduceIte, AlgRep.eval_eq_mulG_dlog,
        AlgRep.dlog_unit, hx0]
      simp [hk] at hpk
      exact hpk.symm
    · simp only [hpk, ↓reduceIte, hrEval k hk]
      simp [hk]

/-- Effective commitment point `R` of a `TnonEntry` (`C.G` if `R₁ + b • R₂ = 0`). -/
def TnonEntry.effR (tn : TnonEntry n E M) : E :=
  let R' := tn.R1 + tn.b.val • tn.R2
  if R' = 0 then C.G else R'

/-- Single-slot step of `rawLinTerms` (extracted as a top-level `def` to prevent
`simp` zeta-expansion blowups). -/
def rawLinStep (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M)) (rep : AlgRep (ZMod n)) (j : ℕ) :
    Option (HsigDom X M × ZMod n) :=
  let c1 := rep.coeff (1 + 2 * j)
  if c1 = 0 then none
  else
    let bCand := rep.coeff (2 + 2 * j) / c1
    match tnons.find? (fun tn => decide (tn.b = bCand)) with
    | none => none
    | some tn =>
      match taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ C.x tg.Q = C.x tn.Q)) with
      | none => none
      | some tg =>
        let R := tn.effR C
        let dom : HsigDom X M := (C.x R, C.x tg.Q, tn.m)
        let c := signCoeff (C.hasEvenY R) *
          (tg.aHonest * signCoeff (C.hasEvenY tg.Q))
        some (dom, -(c1 * c))

/-- Raw `(dom, weight)` terms predicted from `rep`'s session-nonce ratios. -/
def rawLinTerms (qS : ℕ) (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M)) (rep : AlgRep (ZMod n)) :
    List (HsigDom X M × ZMod n) :=
  (List.range qS).filterMap (rawLinStep C taggs tnons rep)

/-- Canonical formal `LinForm` predicting `delta0 qS rep slots` over `Hsig`. -/
def buildLinForm (qS : ℕ) (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M)) (rep : AlgRep (ZMod n)) :
    LinForm (HsigDom X M) n :=
  LinForm.mkCanon (rep.coeff 0) (rawLinTerms C qS taggs tnons rep)

theorem buildLinForm_wf (qS : ℕ) (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M)) (rep : AlgRep (ZMod n)) :
    (buildLinForm C qS taggs tnons rep).Wf :=
  LinForm.mkCanon_wf _ _

/-- Prepending a new `tgNew` whose `Q` does not x-collide with any `tn ∈ tnons`
leaves `buildLinForm` unchanged for every `rep`. -/
theorem buildLinForm_cons_tagg {qS : ℕ} {tgNew : TaggEntry n E X M}
    {taggs : List (TaggEntry n E X M)} {tnons : List (TnonEntry n E M)}
    (rep : AlgRep (ZMod n))
    (hnoCol : tgNew.Q ≠ 0 → ∀ tn ∈ tnons, C.x tgNew.Q ≠ C.x tn.Q) :
    buildLinForm C qS (tgNew :: taggs) tnons rep =
      buildLinForm C qS taggs tnons rep := by
  unfold buildLinForm rawLinTerms
  congr 1
  apply List.filterMap_congr
  intro j _
  unfold rawLinStep
  by_cases hc1 : rep.coeff (1 + 2 * j) = 0
  · simp [hc1]
  · simp only [hc1, ↓reduceIte]
    cases htn : tnons.find?
        (fun tn => decide (tn.b = rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j))) with
    | none => rfl
    | some tn =>
      dsimp only
      have htnMem := List.mem_of_find?_eq_some htn
      have hfalse : decide (tgNew.Q ≠ 0 ∧ C.x tgNew.Q = C.x tn.Q) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨hq0, hxeq⟩
        exact hnoCol hq0 tn htnMem hxeq
      rw [List.find?_cons, hfalse]

/-- Prepending a new `tnNew` whose `b` avoids `rep`'s ratios leaves
`buildLinForm` unchanged. -/
theorem buildLinForm_cons_tnon {qS : ℕ} {tnNew : TnonEntry n E M}
    {taggs : List (TaggEntry n E X M)} {tnons : List (TnonEntry n E M)}
    (rep : AlgRep (ZMod n))
    (hnoRatio : ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 →
      rep.coeff (2 + 2 * j) - tnNew.b * rep.coeff (1 + 2 * j) ≠ 0) :
    buildLinForm C qS taggs (tnNew :: tnons) rep =
      buildLinForm C qS taggs tnons rep := by
  unfold buildLinForm rawLinTerms
  congr 1
  apply List.filterMap_congr
  intro j hj
  have hjlt : j < qS := List.mem_range.mp hj
  unfold rawLinStep
  by_cases hc1 : rep.coeff (1 + 2 * j) = 0
  · simp [hc1]
  · simp only [hc1, ↓reduceIte]
    have hne : tnNew.b ≠ rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j) := by
      intro heq
      apply hnoRatio j hjlt hc1
      rw [heq, div_mul_cancel₀ _ hc1, sub_self]
    simp [decide_eq_false hne]

/-- Passive bad-event check on initializing `< n` key list `L` in `Tagg`
(`G1` x-collision + `G3` already-resolved `formB = 0`). -/
def checkTagg (pk1 : E) (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M)) (tsigs : List (TsigEntry n E X M))
    (hsig : List (HsigDom X M × ZMod n))
    (L : List E) (Qpt : E) (formB : LinForm (HsigDom X M) n) : Bool :=
  let badG1 := decide (Qpt ≠ 0) &&
    (taggs.any (fun tg => decide (tg.Q ≠ 0 ∧ C.x Qpt = C.x tg.Q)) ||
      tnons.any (fun tn => decide (C.x Qpt = C.x tn.Q)) ||
      tsigs.any (fun ts => decide (C.x Qpt = C.x ts.Q)))
  let badG3 := decide (pk1 ∈ L) && formB.isResolved hsig &&
    decide (formB.eval hsig = 0)
  badG1 || badG3

/-- Passive bad-event check on fresh `b` in `Tnon` (`G4` output collision +
`G5` session-nonce ratio collisions against `taggs` and `tsigs`). -/
def checkTnon (qS : ℕ) (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M)) (tsigs : List (TsigEntry n E X M))
    (b : ZMod n) : Bool :=
  let badG4 := tnons.any (fun tn => decide (tn.b = b))
  let badG5Q := taggs.any (fun tg =>
    (List.range qS).any (fun j =>
      decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
        tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j) = 0)))
  let badG5R := tsigs.any (fun ts =>
    (List.range qS).any (fun j =>
      decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
        ts.repR.coeff (2 + 2 * j) - b * ts.repR.coeff (1 + 2 * j) = 0)))
  let badG5F := tsigs.any (fun ts =>
    match ts.matchedTagg with
    | none => false
    | some tg =>
      let rf := tsigRepF C ts tg
      (List.range qS).any (fun j =>
        decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
          rf.coeff (2 + 2 * j) - b * rf.coeff (1 + 2 * j) = 0)))
  badG4 || badG5Q || badG5R || badG5F

/-- Passive bad-event check on fresh `(dom, e)` in `Tsig` (`G6a` ratio cancel,
`G6b` coordinate cancel, `G6c` `justResolvedZero` on existing `linForms`, and
`G6d` initial non-vanishing / unresolved-slope protection for `formD`). -/
def checkTsig (qS : ℕ) (pk1 : E) (tnons : List (TnonEntry n E M))
    (hsig : List (HsigDom X M × ZMod n))
    (linForms : List (LinForm (HsigDom X M) n))
    (dom : HsigDom X M) (R : E) (repR : AlgRep (ZMod n))
    (matchedTagg : Option (TaggEntry n E X M))
    (formA : LinForm (HsigDom X M) n) (e : ZMod n) : Bool :=
  let badForms := linForms.any (fun F => F.justResolvedZero hsig dom e)
  match matchedTagg with
  | none => badForms
  | some tg =>
    let eps := signCoeff (n := n) (C.hasEvenY R)
    let gQ := signCoeff (n := n) (C.hasEvenY tg.Q)
    let rf := forgeRep repR tg.repQ (C.hasEvenY R) e gQ
    let badG6a := tnons.any (fun tn =>
      (List.range qS).any (fun j =>
        let uQ := tg.repQ.coeff (2 + 2 * j) - tn.b * tg.repQ.coeff (1 + 2 * j)
        decide (uQ ≠ 0 ∧
          rf.coeff (2 + 2 * j) - tn.b * rf.coeff (1 + 2 * j) = 0)))
    let badG6b := (List.range qS).any (fun j =>
      decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧ rf.coeff (1 + 2 * j) = 0))
    let badG6d :=
      if !(decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
          decide (dom ∉ tg.formB.keys)) then
        false
      else
        let formD := LinForm.scaleAdd eps formA (e * gQ) tg.formB
        if tg.formB.isResolved hsig then
          formA.isResolved hsig && decide (formD.eval hsig = 0)
        else
          match tg.formB.terms.find? (fun p => !inTbl hsig p.1) with
          | none => false
          | some (d1, wB1) =>
            decide (eps * formA.coeffOf d1 + (e * gQ) * wB1 = 0)
    badForms || badG6a || badG6b || badG6d

/-- Optional `formD` registered into `linForms` on a fresh `Tsig` draw. -/
def newTsigForms (pk1 : E) (dom : HsigDom X M) (R : E)
    (matchedTagg : Option (TaggEntry n E X M))
    (formA : LinForm (HsigDom X M) n) (e : ZMod n) :
    List (LinForm (HsigDom X M) n) :=
  match matchedTagg with
  | none => []
  | some tg =>
    if decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
        decide (dom ∉ tg.formB.keys) then
      [LinForm.scaleAdd (signCoeff (C.hasEvenY R)) formA
        (e * signCoeff (C.hasEvenY tg.Q)) tg.formB]
    else
      []

/-! ## Timestampless guard invariant and preservation -/

/-- Timestampless relational invariant maintained whenever `bad = false`. -/
structure GuardInv (qS : ℕ) (pk1 : E)
    (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M))
    (tsigs : List (TsigEntry n E X M))
    (hsig : List (HsigDom X M × ZMod n))
    (linForms : List (LinForm (HsigDom X M) n))
    (slots : List (Option (SessionEq n)))
    (signed : List (List E × M)) : Prop where
  hsig_nodup : (hsig.map Prod.fst).Nodup
  tsig_in_hsig : ∀ ts ∈ tsigs,
    inTbl hsig ts.dom = true ∧ lookupTbl hsig ts.dom = ts.e
  linForms_ok : ∀ F ∈ linForms,
    F.Wf ∧ (F.isResolved hsig = true → F.eval hsig ≠ 0)
  tagg_nodup : (taggs.map (·.L)).Nodup
  tagg_x_inj : ∀ tg1 ∈ taggs, ∀ tg2 ∈ taggs,
    tg1.Q ≠ 0 → tg2.Q ≠ 0 → C.x tg1.Q = C.x tg2.Q → tg1 = tg2
  tagg_props : ∀ tg ∈ taggs,
    tg.repQ.betas.length = 2 * qS + 1 ∧
      tg.formB = buildLinForm C qS taggs tnons tg.repQ ∧
      (pk1 ∈ tg.L → tg.formB ∈ linForms)
  tnon_b_nodup : (tnons.map (·.b)).Nodup
  tsig_props : ∀ ts ∈ tsigs,
    ts.repR.betas.length = 2 * qS + 1 ∧
      ts.matchedTagg =
        taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ C.x tg.Q = C.x ts.Q)) ∧
      ts.formA = buildLinForm C qS taggs tnons ts.repR ∧
      (∀ tg, ts.matchedTagg = some tg →
        (∀ j < qS, tg.repQ.coeff (1 + 2 * j) ≠ 0 →
          (tsigRepF C ts tg).coeff (1 + 2 * j) ≠ 0) ∧
        (∀ tn ∈ tnons, ∀ j < qS,
          (tsigRepF C ts tg).coeff (1 + 2 * j) ≠ 0 →
          (tsigRepF C ts tg).coeff (2 + 2 * j) -
              tn.b * (tsigRepF C ts tg).coeff (1 + 2 * j) = 0 →
            ts.repR.coeff (2 + 2 * j) - tn.b * ts.repR.coeff (1 + 2 * j) = 0 ∧
              tg.repQ.coeff (2 + 2 * j) -
                tn.b * tg.repQ.coeff (1 + 2 * j) = 0) ∧
        (pk1 ∈ tg.L → ts.dom ∉ ts.formA.keys → ts.dom ∉ tg.formB.keys →
          LinForm.scaleAdd (signCoeff (C.hasEvenY ts.R)) ts.formA
            (ts.e * signCoeff (C.hasEvenY tg.Q)) tg.formB ∈ linForms))
  slots_ok : ∀ j < qS, ∀ eq, (slots[j]?).getD none = some eq →
    ∃ tg ∈ taggs, ∃ tn ∈ tnons,
      (tg.L, tn.m) ∈ signed ∧
        tg.Q ≠ 0 ∧ C.x tg.Q = C.x tn.Q ∧
        tn.b = eq.b ∧
        eq.a = tg.aHonest ∧
        eq.g = signCoeff (C.hasEvenY tg.Q) ∧
        eq.gacc = 1 ∧
        eq.evenR = C.hasEvenY (tn.effR C) ∧
          inTbl hsig (C.x (tn.effR C), C.x tg.Q, tn.m) = true ∧
          lookupTbl hsig (C.x (tn.effR C), C.x tg.Q, tn.m) = eq.e

/-- `GuardInv` holds on the initial empty reduction state. -/
theorem guardInv_empty (qS : ℕ) (pk1 : E) :
    GuardInv C qS pk1 ([] : List (TaggEntry n E X M)) [] [] [] []
      (List.replicate qS none) [] where
  hsig_nodup := List.nodup_nil
  tsig_in_hsig := by intro _ h; cases h
  linForms_ok := by intro _ h; cases h
  tagg_nodup := List.nodup_nil
  tagg_x_inj := by intro _ h; cases h
  tagg_props := by intro _ h; cases h
  tnon_b_nodup := List.nodup_nil
  tsig_props := by intro _ h; cases h
  slots_ok := by
    intro j hj eq hs
    rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_replicate] at hs
    cases hs

/-- Construct a fresh `TaggEntry`. -/
def mkTaggEntry (qS : ℕ) (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M))
    (L : List E) (Qpt : E) (repQ : AlgRep (ZMod n)) (aHonest : ZMod n) :
    TaggEntry n E X M :=
  ⟨L, Qpt, repQ, aHonest, buildLinForm C qS taggs tnons repQ⟩

/-- Preservation of `GuardInv` on initializing a fresh `< n` key list `L` when
`checkTagg = false`. -/
theorem guardInv_step_tagg {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E X M)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List E × M)}
    {L : List E} {Qpt : E} {repQ : AlgRep (ZMod n)} {aHonest : ZMod n}
    (hinv : GuardInv C qS pk1 taggs tnons tsigs hsig linForms slots signed)
    (hLfresh : L ∉ taggs.map (·.L))
    (hrepLen : repQ.betas.length = 2 * qS + 1)
    (hnoBad : checkTagg C pk1 taggs tnons tsigs hsig L Qpt
      (buildLinForm C qS taggs tnons repQ) = false) :
    GuardInv C qS pk1
      (mkTaggEntry C qS taggs tnons L Qpt repQ aHonest :: taggs) tnons tsigs hsig
      (if pk1 ∈ L then buildLinForm C qS taggs tnons repQ :: linForms else linForms)
      slots signed := by
  set formB := buildLinForm C qS taggs tnons repQ
  set tgNew := mkTaggEntry C qS taggs tnons L Qpt repQ aHonest
  set linForms' := if pk1 ∈ L then formB :: linForms else linForms
  unfold checkTagg at hnoBad
  simp only [Bool.or_eq_false_iff] at hnoBad
  obtain ⟨hnoG1, hnoG3⟩ := hnoBad
  simp only [Bool.and_eq_false_imp, Bool.or_eq_false_iff,
    decide_eq_true_eq, List.any_eq_false] at hnoG1
  have hnoColTagg : Qpt ≠ 0 → ∀ tg ∈ taggs, tg.Q ≠ 0 → C.x Qpt ≠ C.x tg.Q := by
    intro hq0 tg htg htg0 heq
    exact (hnoG1 hq0).1.1 tg htg ⟨htg0, heq⟩
  have hnoColTnon : Qpt ≠ 0 → ∀ tn ∈ tnons, C.x Qpt ≠ C.x tn.Q := by
    intro hq0 tn htn heq
    exact (hnoG1 hq0).1.2 tn htn heq
  have hnoColTsig : Qpt ≠ 0 → ∀ ts ∈ tsigs, C.x Qpt ≠ C.x ts.Q := by
    intro hq0 ts hts heq
    exact (hnoG1 hq0).2 ts hts heq
  have hsubLf : ∀ F ∈ linForms, F ∈ linForms' := by
    intro F hF
    by_cases hp : pk1 ∈ L <;> simp [linForms', hp, hF]
  refine
    { hsig_nodup := hinv.hsig_nodup
      tsig_in_hsig := hinv.tsig_in_hsig
      linForms_ok := ?_
      tagg_nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hLfresh, hinv.tagg_nodup⟩
      tagg_x_inj := ?_
      tagg_props := ?_
      tnon_b_nodup := hinv.tnon_b_nodup
      tsig_props := ?_
      slots_ok := ?_ }
  · intro F hF
    by_cases hp : pk1 ∈ L
    · simp only [linForms', hp, ↓reduceIte, List.mem_cons] at hF
      rcases hF with rfl | hOld
      · refine ⟨buildLinForm_wf C qS taggs tnons repQ, ?_⟩
        intro hres
        have hpB : decide (pk1 ∈ L) = true := decide_eq_true hp
        change (decide (pk1 ∈ L) && formB.isResolved hsig &&
          decide (formB.eval hsig = 0)) = false at hnoG3
        simp only [hpB, hres, Bool.true_and, decide_eq_false_iff_not] at hnoG3
        exact hnoG3
      · exact hinv.linForms_ok F hOld
    · simp only [linForms', hp, ↓reduceIte] at hF
      exact hinv.linForms_ok F hF
  · intro tg1 h1 tg2 h2 hq1 hq2 hxeq
    rcases List.mem_cons.mp h1 with rfl | h1Old <;>
      rcases List.mem_cons.mp h2 with rfl | h2Old
    · rfl
    · exact (hnoColTagg hq1 tg2 h2Old hq2 hxeq).elim
    · exact (hnoColTagg hq2 tg1 h1Old hq1 hxeq.symm).elim
    · exact hinv.tagg_x_inj tg1 h1Old tg2 h2Old hq1 hq2 hxeq
  · intro tg htg
    rcases List.mem_cons.mp htg with rfl | hOld
    · refine ⟨hrepLen, ?_, ?_⟩
      · exact (buildLinForm_cons_tagg C (tgNew := tgNew) repQ hnoColTnon).symm
      · intro hp
        change pk1 ∈ L at hp
        change formB ∈ linForms'
        simp [linForms', hp]
    · obtain ⟨hlen, hfb, hmem⟩ := hinv.tagg_props tg hOld
      refine ⟨hlen, ?_, fun hp => hsubLf _ (hmem hp)⟩
      rw [hfb, buildLinForm_cons_tagg C (tgNew := tgNew) tg.repQ hnoColTnon]
  · intro ts hts
    obtain ⟨hlen, hmt, hfa, hrest⟩ := hinv.tsig_props ts hts
    have hfind : (tgNew :: taggs).find?
        (fun tg => decide (tg.Q ≠ 0 ∧ C.x tg.Q = C.x ts.Q)) =
        taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ C.x tg.Q = C.x ts.Q)) := by
      have hf : decide (tgNew.Q ≠ 0 ∧ C.x tgNew.Q = C.x ts.Q) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨hq0, hxeq⟩
        exact hnoColTsig hq0 ts hts hxeq
      rw [List.find?_cons, hf]
    refine ⟨hlen, by rw [hfind, hmt], ?_, ?_⟩
    · rw [hfa, buildLinForm_cons_tagg C (tgNew := tgNew) ts.repR hnoColTnon]
    · intro tg htg
      obtain ⟨hc1, hrat, hsc⟩ := hrest tg htg
      exact ⟨hc1, hrat, fun hp hk1 hk2 => hsubLf _ (hsc hp hk1 hk2)⟩
  · intro j hj eq hs
    obtain ⟨tg, htg, tn, htn, rest⟩ := hinv.slots_ok j hj eq hs
    exact ⟨tg, List.mem_cons_of_mem _ htg, tn, htn, rest⟩

/-- Preservation of `GuardInv` on a fresh `Tnon` draw `b` when `checkTnon = false`. -/
theorem guardInv_step_tnon {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E X M)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List E × M)}
    {tnNew : TnonEntry n E M}
    (hinv : GuardInv C qS pk1 taggs tnons tsigs hsig linForms slots signed)
    (hnoBad : checkTnon C qS taggs tnons tsigs tnNew.b = false) :
    GuardInv C qS pk1 taggs (tnNew :: tnons) tsigs hsig linForms slots signed := by
  unfold checkTnon at hnoBad
  simp only [Bool.or_eq_false_iff] at hnoBad
  obtain ⟨⟨⟨hnoG4, hnoG5Q⟩, hnoG5R⟩, hnoG5F⟩ := hnoBad
  have hbFresh : tnNew.b ∉ tnons.map (·.b) := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨tn, htn, hbeq⟩ := hmem
    have h1 : tnons.any (fun t => decide (t.b = tnNew.b)) = true :=
      List.any_eq_true.mpr ⟨tn, htn, decide_eq_true hbeq⟩
    rw [h1] at hnoG4
    cases hnoG4
  refine
    { hsig_nodup := hinv.hsig_nodup
      tsig_in_hsig := hinv.tsig_in_hsig
      linForms_ok := hinv.linForms_ok
      tagg_nodup := hinv.tagg_nodup
      tagg_x_inj := hinv.tagg_x_inj
      tagg_props := ?_
      tnon_b_nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hbFresh, hinv.tnon_b_nodup⟩
      tsig_props := ?_
      slots_ok := ?_ }
  · intro tg htg
    obtain ⟨hlen, hfb, hmem⟩ := hinv.tagg_props tg htg
    refine ⟨hlen, ?_, hmem⟩
    rw [hfb, buildLinForm_cons_tnon C tg.repQ]
    intro j hj hc1 heq
    have h1 : taggs.any (fun t => (List.range qS).any (fun k =>
        decide (t.repQ.coeff (1 + 2 * k) ≠ 0 ∧
          t.repQ.coeff (2 + 2 * k) - tnNew.b * t.repQ.coeff (1 + 2 * k) = 0))) = true :=
      List.any_eq_true.mpr ⟨tg, htg,
        List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨hc1, heq⟩⟩⟩
    rw [h1] at hnoG5Q
    cases hnoG5Q
  · intro ts hts
    obtain ⟨hlen, hmt, hfa, hrest⟩ := hinv.tsig_props ts hts
    refine ⟨hlen, hmt, ?_, ?_⟩
    · rw [hfa, buildLinForm_cons_tnon C ts.repR]
      intro j hj hc1 heq
      have h1 : tsigs.any (fun t => (List.range qS).any (fun k =>
          decide (t.repR.coeff (1 + 2 * k) ≠ 0 ∧
            t.repR.coeff (2 + 2 * k) - tnNew.b * t.repR.coeff (1 + 2 * k) = 0))) = true :=
        List.any_eq_true.mpr ⟨ts, hts,
          List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨hc1, heq⟩⟩⟩
      rw [h1] at hnoG5R
      cases hnoG5R
    · intro tg htg
      obtain ⟨hc1, hrat, hsc⟩ := hrest tg htg
      refine ⟨hc1, ?_, hsc⟩
      intro tn htn j hj hrf1 hrfEq
      rcases List.mem_cons.mp htn with rfl | htnOld
      · exfalso
        have h1 : tsigs.any (fun t =>
            match t.matchedTagg with
            | none => false
            | some tg' =>
              let rf := tsigRepF C t tg'
              (List.range qS).any (fun k =>
                decide (rf.coeff (1 + 2 * k) ≠ 0 ∧
                  rf.coeff (2 + 2 * k) - tn.b * rf.coeff (1 + 2 * k) = 0))) = true :=
          List.any_eq_true.mpr ⟨ts, hts, by
            rw [htg]
            exact List.any_eq_true.mpr
              ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨hrf1, hrfEq⟩⟩⟩
        rw [h1] at hnoG5F
        cases hnoG5F
      · exact hrat tn htnOld j hj hrf1 hrfEq
  · intro j hj eq hs
    obtain ⟨tg, htg, tn, htn, rest⟩ := hinv.slots_ok j hj eq hs
    exact ⟨tg, htg, tn, List.mem_cons_of_mem _ htn, rest⟩

/-- Find the unique `TaggEntry` matching `x(Q)` if any. -/
def matchedTaggOf (taggs : List (TaggEntry n E X M)) (Q : E) :
    Option (TaggEntry n E X M) :=
  taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ C.x tg.Q = C.x Q))

/-- Construct a fresh `TsigEntry`. -/
def mkTsigEntry (qS : ℕ) (taggs : List (TaggEntry n E X M))
    (tnons : List (TnonEntry n E M))
    (dom : HsigDom X M) (R Q : E) (repR : AlgRep (ZMod n)) (e : ZMod n) :
    TsigEntry n E X M :=
  ⟨dom, R, Q, repR, e, matchedTaggOf C taggs Q, buildLinForm C qS taggs tnons repR⟩

/-- Preservation of `GuardInv` on a fresh `Tsig` draw `(dom, e)` when
`checkTsig = false`. -/
theorem guardInv_step_tsig {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E X M)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List E × M)}
    {dom : HsigDom X M} {R Q : E} {repR : AlgRep (ZMod n)} {e : ZMod n}
    (hinv : GuardInv C qS pk1 taggs tnons tsigs hsig linForms slots signed)
    (hdomFresh : dom ∉ hsig.map Prod.fst)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hnoBad : checkTsig C qS pk1 tnons hsig linForms dom R repR
      (matchedTaggOf C taggs Q)
      (buildLinForm C qS taggs tnons repR) e = false) :
    GuardInv C qS pk1 taggs tnons
      (mkTsigEntry C qS taggs tnons dom R Q repR e :: tsigs)
      ((dom, e) :: hsig)
      (newTsigForms C pk1 dom R (matchedTaggOf C taggs Q)
        (buildLinForm C qS taggs tnons repR) e ++ linForms)
      slots signed := by
  set matched := matchedTaggOf C taggs Q with hmatchedDef
  set formA := buildLinForm C qS taggs tnons repR with hformADef
  set tsNew := mkTsigEntry C qS taggs tnons dom R Q repR e
  set hsig' := (dom, e) :: hsig
  set linForms' := newTsigForms C pk1 dom R matched formA e ++ linForms
  have hinFresh : inTbl hsig dom = false := by
    unfold inTbl
    cases hf : hsig.find? (fun q => decide (q.1 = dom)) with
    | none => rfl
    | some p =>
      exfalso
      have hm := List.mem_of_find?_eq_some hf
      have heq := of_decide_eq_true
        (List.find?_some (p := fun (q : HsigDom X M × ZMod n) => decide (q.1 = dom)) hf)
      exact hdomFresh (List.mem_map.mpr ⟨p, hm, heq⟩)
  have hnoBadForms : ∀ F ∈ linForms, F.justResolvedZero hsig dom e = false := by
    intro F hF
    by_contra htr
    have htr' : F.justResolvedZero hsig dom e = true := Bool.eq_true_of_not_eq_false htr
    have hany : linForms.any (fun G => G.justResolvedZero hsig dom e) = true :=
      List.any_eq_true.mpr ⟨F, hF, htr'⟩
    have hnb := hnoBad
    change checkTsig C qS pk1 tnons hsig linForms dom R repR matched formA e = false at hnb
    unfold checkTsig at hnb
    cases hmt : matched <;> simp [hmt, hany] at hnb
  have hsubLf : ∀ F ∈ linForms, F ∈ linForms' :=
    fun F hF => List.mem_append_right _ hF
  refine
    { hsig_nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hdomFresh, hinv.hsig_nodup⟩
      tsig_in_hsig := ?_
      linForms_ok := ?_
      tagg_nodup := hinv.tagg_nodup
      tagg_x_inj := hinv.tagg_x_inj
      tagg_props := fun tg htg => by
        obtain ⟨h1, h2, h3⟩ := hinv.tagg_props tg htg
        exact ⟨h1, h2, fun hp => hsubLf _ (h3 hp)⟩
      tnon_b_nodup := hinv.tnon_b_nodup
      tsig_props := ?_
      slots_ok := ?_ }
  · intro ts hts
    rcases List.mem_cons.mp hts with rfl | hOld
    · exact ⟨by simp [tsNew, mkTsigEntry, hsig'], lookupTbl_cons_eq dom e hsig⟩
    · obtain ⟨hin, hlk⟩ := hinv.tsig_in_hsig ts hOld
      have hne : dom ≠ ts.dom := inTbl_eq_false_ne hinFresh hin
      exact ⟨by simp [hsig', hin],
        by rw [show hsig' = (dom, e) :: hsig from rfl, lookupTbl_cons_ne e hsig hne, hlk]⟩
  · intro F hF
    rcases List.mem_append.mp hF with hNew | hOld
    · unfold newTsigForms at hNew
      cases hmt : matched with
      | none => simp [hmt] at hNew
      | some tg =>
        simp only [hmt] at hNew
        by_cases hcond : (decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
            decide (dom ∉ tg.formB.keys)) = true
        · simp only [hcond, ↓reduceIte, List.mem_singleton] at hNew
          subst hNew
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hpkIn, hnotA⟩, hnotB⟩ := hcond
          have htgMem : tg ∈ taggs := List.mem_of_find?_eq_some hmt
          have hfbMem : tg.formB ∈ linForms := (hinv.tagg_props tg htgMem).2.2 hpkIn
          obtain ⟨hfbWf, hfbOk⟩ := hinv.linForms_ok tg.formB hfbMem
          have hfaWf : formA.Wf := buildLinForm_wf C qS taggs tnons repR
          set eps := signCoeff (n := n) (C.hasEvenY R)
          set gQ := signCoeff (n := n) (C.hasEvenY tg.Q)
          set formD := LinForm.scaleAdd eps formA (e * gQ) tg.formB
          refine ⟨LinForm.scaleAdd_wf eps formA (e * gQ) tg.formB, ?_⟩
          have hnotD : dom ∉ formD.keys := LinForm.scaleAdd_not_mem_keys hnotA hnotB
          rw [LinForm.isResolved_cons_of_not_mem_keys hnotD,
            LinForm.eval_cons_of_not_mem_keys hnotD]
          intro hresD
          unfold checkTsig at hnoBad
          change checkTsig C qS pk1 tnons hsig linForms dom R repR matched formA e = false
            at hnoBad
          unfold checkTsig at hnoBad
          simp only [hmt, Bool.or_eq_false_iff] at hnoBad
          have hnoG6d := hnoBad.2
          have hcondTrue : (decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
              decide (dom ∉ tg.formB.keys)) = true := by
            simp [hpkIn, hnotA, hnotB]
          rw [hcondTrue] at hnoG6d
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnoG6d
          by_cases hresB : tg.formB.isResolved hsig = true
          · rw [hresB] at hnoG6d
            simp only [↓reduceIte] at hnoG6d
            by_cases hresA : formA.isResolved hsig = true
            · rw [hresA, Bool.true_and, decide_eq_false_iff_not] at hnoG6d
              exact hnoG6d
            · exfalso
              have hresAF : formA.isResolved hsig = false := Bool.eq_false_iff.mpr hresA
              unfold LinForm.isResolved at hresAF
              rw [List.all_eq_false] at hresAF
              obtain ⟨⟨d1, wA1⟩, hpA, hnpA⟩ := hresAF
              have hin1 : inTbl hsig d1 = false := Bool.eq_false_iff.mpr hnpA
              have hnot1B : d1 ∉ tg.formB.keys := by
                intro hmB
                rw [LinForm.keys, List.mem_map] at hmB
                obtain ⟨q, hq, hqEq⟩ := hmB
                unfold LinForm.isResolved at hresB
                rw [List.all_eq_true] at hresB
                have hinB := hresB q hq
                rw [hqEq, hin1] at hinB
                cases hinB
              have hwB0 : tg.formB.coeffOf d1 = 0 :=
                LinForm.coeffOf_eq_zero_of_not_mem_keys hnot1B
              have hwA : formA.coeffOf d1 = wA1 :=
                LinForm.coeffOf_eq_of_mem hfaWf hpA
              have hwA1nz : wA1 ≠ 0 := hfaWf.2 (d1, wA1) hpA
              have hd1Coeff : formD.coeffOf d1 ≠ 0 := by
                rw [LinForm.scaleAdd_coeffOf hfaWf hfbWf, hwA, hwB0, mul_zero, add_zero]
                intro hz
                have hsq := Extraction.signCoeff_sq (n := n) (C.hasEvenY R)
                have : wA1 = 0 := by
                  calc wA1 = (eps * eps) * wA1 := by rw [hsq, one_mul]
                    _ = eps * (eps * wA1) := by ring
                    _ = eps * 0 := by rw [hz]
                    _ = 0 := mul_zero _
                exact hwA1nz this
              have hmD := LinForm.mem_terms_of_coeffOf_ne_zero hd1Coeff
              unfold LinForm.isResolved at hresD
              rw [List.all_eq_true] at hresD
              have hinD := hresD _ hmD
              dsimp only at hinD
              rw [hin1] at hinD
              cases hinD
          · exfalso
            have hresBF : tg.formB.isResolved hsig = false := Bool.eq_false_iff.mpr hresB
            rw [hresBF] at hnoG6d
            simp only [Bool.false_eq_true, ↓reduceIte] at hnoG6d
            cases hf1 : tg.formB.terms.find? (fun p => !inTbl hsig p.1) with
            | none =>
              rw [List.find?_eq_none] at hf1
              unfold LinForm.isResolved at hresBF
              rw [List.all_eq_false] at hresBF
              obtain ⟨p, hp, hnp⟩ := hresBF
              exact hf1 p hp (by simp [Bool.eq_false_iff.mpr hnp])
            | some p1 =>
              rcases p1 with ⟨d1, wB1⟩
              rw [hf1] at hnoG6d
              dsimp only at hnoG6d
              rw [decide_eq_false_iff_not] at hnoG6d
              have hp1Mem := List.mem_of_find?_eq_some hf1
              have hp1Unres := List.find?_some
                (p := fun (p : HsigDom X M × ZMod n) => !inTbl hsig p.1) hf1
              dsimp only at hp1Unres
              rw [Bool.not_eq_true'] at hp1Unres
              have hwB1 : tg.formB.coeffOf d1 = wB1 :=
                LinForm.coeffOf_eq_of_mem hfbWf hp1Mem
              have hd1Coeff : formD.coeffOf d1 ≠ 0 := by
                rw [LinForm.scaleAdd_coeffOf hfaWf hfbWf, hwB1]
                exact hnoG6d
              have hmD := LinForm.mem_terms_of_coeffOf_ne_zero hd1Coeff
              unfold LinForm.isResolved at hresD
              rw [List.all_eq_true] at hresD
              have hinD := hresD _ hmD
              dsimp only at hinD
              rw [hp1Unres] at hinD
              cases hinD
        · have hcondF : (decide (pk1 ∈ tg.L) && decide (dom ∉ formA.keys) &&
              decide (dom ∉ tg.formB.keys)) = false := Bool.eq_false_iff.mpr hcond
          rw [hcondF] at hNew
          simp at hNew
    · obtain ⟨hwf, hok⟩ := hinv.linForms_ok F hOld
      exact ⟨hwf, LinForm.eval_ne_zero_cons hok hinFresh (hnoBadForms F hOld)⟩
  · intro ts hts
    rcases List.mem_cons.mp hts with rfl | hOld
    · refine ⟨hrepRLen, rfl, rfl, ?_⟩
      intro tg htg
      change matched = some tg at htg
      change checkTsig C qS pk1 tnons hsig linForms dom R repR matched formA e = false
        at hnoBad
      unfold checkTsig at hnoBad
      rw [htg] at hnoBad
      simp only [Bool.or_eq_false_iff] at hnoBad
      obtain ⟨⟨⟨_, hnoG6a⟩, hnoG6b⟩, _⟩ := hnoBad
      simp only [List.any_eq_false, List.mem_range, decide_eq_true_eq, not_and] at hnoG6a hnoG6b
      refine ⟨?_, ?_, ?_⟩
      · intro j hj hq1
        exact hnoG6b j hj hq1
      · intro tn htn j hj _ hrfEq
        have huQ0 : tg.repQ.coeff (2 + 2 * j) - tn.b * tg.repQ.coeff (1 + 2 * j) = 0 := by
          by_contra huQnz
          exact hnoG6a tn htn
            (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨huQnz, hrfEq⟩⟩)
        refine ⟨?_, huQ0⟩
        have htgMem : tg ∈ taggs := List.mem_of_find?_eq_some (hmatchedDef ▸ htg)
        have hqLen : tg.repQ.betas.length = 2 * qS + 1 :=
          (hinv.tagg_props tg htgMem).1
        have hlenEq : repR.betas.length = tg.repQ.betas.length :=
          hrepRLen.trans hqLen.symm
        have hc1 := Extraction.forgeRep_coeff hlenEq (C.hasEvenY R) e
          (signCoeff (C.hasEvenY tg.Q)) (1 + 2 * j)
        have hc2 := Extraction.forgeRep_coeff hlenEq (C.hasEvenY R) e
          (signCoeff (C.hasEvenY tg.Q)) (2 + 2 * j)
        change (forgeRep repR tg.repQ (C.hasEvenY R) e
          (signCoeff (C.hasEvenY tg.Q))).coeff (2 + 2 * j) -
          tn.b * (forgeRep repR tg.repQ (C.hasEvenY R) e
            (signCoeff (C.hasEvenY tg.Q))).coeff (1 + 2 * j) = 0 at hrfEq
        rw [hc1, hc2] at hrfEq
        set eps := signCoeff (n := n) (C.hasEvenY R)
        set uR := repR.coeff (2 + 2 * j) - tn.b * repR.coeff (1 + 2 * j)
        have hlin : eps * uR =
            (eps * repR.coeff (2 + 2 * j) +
              e * signCoeff (C.hasEvenY tg.Q) * tg.repQ.coeff (2 + 2 * j) -
              tn.b * (eps * repR.coeff (1 + 2 * j) +
                e * signCoeff (C.hasEvenY tg.Q) * tg.repQ.coeff (1 + 2 * j))) -
            e * signCoeff (C.hasEvenY tg.Q) *
              (tg.repQ.coeff (2 + 2 * j) - tn.b * tg.repQ.coeff (1 + 2 * j)) := by ring
        have hepsU0 : eps * uR = 0 := by rw [hlin, hrfEq, huQ0]; ring
        have hsq := Extraction.signCoeff_sq (n := n) (C.hasEvenY R)
        calc uR = (eps * eps) * uR := by rw [hsq, one_mul]
          _ = eps * (eps * uR) := by ring
          _ = eps * 0 := by rw [hepsU0]
          _ = 0 := mul_zero _
      · intro hpk hkA hkB
        change dom ∉ formA.keys at hkA
        change dom ∉ tg.formB.keys at hkB
        change LinForm.scaleAdd (signCoeff (C.hasEvenY R)) formA
          (e * signCoeff (C.hasEvenY tg.Q)) tg.formB ∈ linForms'
        apply List.mem_append_left
        unfold newTsigForms
        simp [htg, hpk, hkA, hkB]
    · obtain ⟨hlen, hmt, hfa, hrest⟩ := hinv.tsig_props ts hOld
      refine ⟨hlen, hmt, hfa, fun tg htg => ?_⟩
      obtain ⟨hc1, hrat, hsc⟩ := hrest tg htg
      exact ⟨hc1, hrat, fun hp hk1 hk2 => hsubLf _ (hsc hp hk1 hk2)⟩
  · intro j hj eq hs
    obtain ⟨tg, htg, tn, htn, hsigMem, hq0, hxeq, hbeq, ha, hg, hgacc, hev, hin, hlk⟩ :=
      hinv.slots_ok j hj eq hs
    have hne : dom ≠ (C.x (tn.effR C), C.x tg.Q, tn.m) := inTbl_eq_false_ne hinFresh hin
    exact ⟨tg, htg, tn, htn, hsigMem, hq0, hxeq, hbeq, ha, hg, hgacc, hev,
      by simp [hsig', hin],
      by rw [show hsig' = (dom, e) :: hsig from rfl, lookupTbl_cons_ne e hsig hne, hlk]⟩

/-! ## Deterministic rank non-degeneracy (`nondeg_of_win_and_not_bad`) -/

omit [Fact n.Prime] [DecidableEq M] in
private theorem taggs_find?_eq_some {taggs : List (TaggEntry n E X M)}
    {tg : TaggEntry n E X M} {Q : E}
    (htaggInj : ∀ tg1 ∈ taggs, ∀ tg2 ∈ taggs,
      tg1.Q ≠ 0 → tg2.Q ≠ 0 → C.x tg1.Q = C.x tg2.Q → tg1 = tg2)
    (htg : tg ∈ taggs) (hq0 : tg.Q ≠ 0) (hxeq : C.x tg.Q = C.x Q) :
    taggs.find? (fun t => decide (t.Q ≠ 0 ∧ C.x t.Q = C.x Q)) = some tg := by
  induction taggs with
  | nil => cases htg
  | cons hd tl ih =>
    simp only [List.find?_cons]
    rcases List.mem_cons.mp htg with rfl | htl
    · simp [hq0, hxeq]
    · by_cases hhd : hd.Q ≠ 0 ∧ C.x hd.Q = C.x Q
      · have heqTg := htaggInj hd List.mem_cons_self tg
          (List.mem_cons_of_mem _ htl) hhd.1 hq0 (hhd.2.trans hxeq.symm)
        subst heqTg
        simp [hhd]
      · simp only [decide_eq_false hhd]
        exact ih (fun a ha b hb => htaggInj a (List.mem_cons_of_mem _ ha)
          b (List.mem_cons_of_mem _ hb)) htl

private theorem rawLinTerms_eval_eq_delta0 {qS : ℕ}
    {taggs : List (TaggEntry n E X M)}
    {tnons : List (TnonEntry n E M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List E × M)}
    {rep : AlgRep (ZMod n)} {domStar : HsigDom X M}
    (htaggInj : ∀ tg1 ∈ taggs, ∀ tg2 ∈ taggs,
      tg1.Q ≠ 0 → tg2.Q ≠ 0 → C.x tg1.Q = C.x tg2.Q → tg1 = tg2)
    (htnonNd : (tnons.map (·.b)).Nodup)
    (hslots : ∀ j < qS, ∀ eq, (slots[j]?).getD none = some eq →
      ∃ tg ∈ taggs, ∃ tn ∈ tnons,
        (tg.L, tn.m) ∈ signed ∧
          tg.Q ≠ 0 ∧ C.x tg.Q = C.x tn.Q ∧
          tn.b = eq.b ∧
          eq.a = tg.aHonest ∧
          eq.g = signCoeff (C.hasEvenY tg.Q) ∧
          eq.gacc = 1 ∧
          eq.evenR = C.hasEvenY (tn.effR C) ∧
            inTbl hsig (C.x (tn.effR C), C.x tg.Q, tn.m) = true ∧
            lookupTbl hsig (C.x (tn.effR C), C.x tg.Q, tn.m) = eq.e)
    (hdomNe : ∀ tg ∈ taggs, tg.Q ≠ 0 → ∀ m, (tg.L, m) ∈ signed →
      ∀ r, (r, C.x tg.Q, m) ≠ domStar)
    (hactive : ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        rep.coeff (2 + 2 * j) - eq.b * rep.coeff (1 + 2 * j) = 0) :
    domStar ∉ (buildLinForm C qS taggs tnons rep).keys ∧
      (buildLinForm C qS taggs tnons rep).isResolved hsig = true ∧
      (buildLinForm C qS taggs tnons rep).eval hsig = delta0 qS rep slots := by
  have hstep : ∀ j < qS,
      (rep.coeff (1 + 2 * j) = 0 ∧ rawLinStep C taggs tnons rep j = none) ∨
      (∃ eq dom w, (slots[j]?).getD none = some eq ∧
        rawLinStep C taggs tnons rep j = some (dom, w) ∧
        dom ≠ domStar ∧ inTbl hsig dom = true ∧
        w * lookupTbl hsig dom = -(rep.coeff (1 + 2 * j) * eq.d)) := by
    intro j hj
    by_cases hc1 : rep.coeff (1 + 2 * j) = 0
    · exact Or.inl ⟨hc1, by simp [rawLinStep, hc1]⟩
    · obtain ⟨eq, hs, hrat⟩ := hactive j hj hc1
      obtain ⟨tg, htg, tn, htn, hsigMem, hq0, hxeq, hbeq, ha, hg, hgacc, hev, hin, hlk⟩ :=
        hslots j hj eq hs
      have hbCand : rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j) = tn.b := by
        rw [div_eq_iff hc1, hbeq]
        linear_combination hrat
      have hfindTn : tnons.find? (fun t => decide (t.b = tn.b)) = some tn :=
        nodup_find?_eq_some (key := (·.b)) htnonNd htn
      have hfindTg := taggs_find?_eq_some C htaggInj htg hq0 hxeq
      refine Or.inr ⟨eq, (C.x (tn.effR C), C.x tg.Q, tn.m),
        -(rep.coeff (1 + 2 * j) *
          (signCoeff (C.hasEvenY (tn.effR C)) *
            (tg.aHonest * signCoeff (C.hasEvenY tg.Q)))),
        hs, ?_, ?_, hin, ?_⟩
      · simp only [rawLinStep, hc1, ↓reduceIte, hbCand, hfindTn, hfindTg]
      · exact hdomNe tg htg hq0 tn.m hsigMem (C.x (tn.effR C))
      · rw [hlk]
        unfold SessionEq.d SessionEq.eps
        rw [ha, hg, hgacc, hev]
        ring
  have hrawMem : ∀ p ∈ rawLinTerms C qS taggs tnons rep,
      p.1 ≠ domStar ∧ inTbl hsig p.1 = true := by
    intro p hp
    unfold rawLinTerms at hp
    rw [List.mem_filterMap] at hp
    obtain ⟨j, hj, hfn⟩ := hp
    rcases hstep j (List.mem_range.mp hj) with ⟨_, hnone⟩ |
        ⟨_, dom, w, _, hsome, hne, hin, _⟩
    · rw [hnone] at hfn; cases hfn
    · rw [hsome, Option.some.injEq] at hfn
      subst hfn
      exact ⟨hne, hin⟩
  refine ⟨?_, ?_, ?_⟩
  · exact LinForm.mkCanon_not_mem_keys_of_raw _ _ (fun p hp => (hrawMem p hp).1)
  · exact LinForm.mkCanon_isResolved_of_raw _ _ hsig (fun p hp => (hrawMem p hp).2)
  · unfold buildLinForm
    rw [LinForm.mkCanon_eval]
    have hsum :
        ((rawLinTerms C qS taggs tnons rep).map
          (fun p => p.2 * lookupTbl hsig p.1)).sum =
        -((List.range qS).map fun j =>
          match (slots[j]?).getD none with
          | none => (0 : ZMod n)
          | some eq => rep.coeff (1 + 2 * j) * eq.d).sum := by
      have hgen : ∀ l : List ℕ, (∀ j ∈ l, j < qS) →
          ((l.filterMap (rawLinStep C taggs tnons rep)).map
            (fun p => p.2 * lookupTbl hsig p.1)).sum =
            -(l.map fun j =>
              match (slots[j]?).getD none with
              | none => (0 : ZMod n)
              | some eq => rep.coeff (1 + 2 * j) * eq.d).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons j js ih =>
          have hj : j < qS := hl j List.mem_cons_self
          have hjs : ∀ k ∈ js, k < qS := fun k hk => hl k (List.mem_cons_of_mem _ hk)
          rcases hstep j hj with ⟨hc1, hnone⟩ | ⟨eq, dom, w, hs, hsome, _, _, hval⟩
          · simp only [List.filterMap_cons_none hnone, List.map_cons, List.sum_cons,
              ih hjs]
            cases (slots[j]?).getD none <;> simp [hc1]
          · simp only [List.filterMap_cons_some hsome, List.map_cons, List.sum_cons,
              hs, hval, ih hjs]
            ring
      exact hgen (List.range qS) (fun _ hj => List.mem_range.mp hj)
    rw [hsum]
    unfold delta0
    rw [← sub_eq_add_neg]
    congr 2

omit [DecidableEq E] [DecidableEq X] [DecidableEq M] in
/-- Linearity of `delta0` in `forgeRep`. -/
private theorem delta0_forgeRep {qS : ℕ} {repR repQ : AlgRep (ZMod n)}
    (hlen : repR.betas.length = repQ.betas.length)
    (evenR : Bool) (e gQ : ZMod n) (slots : List (Option (SessionEq n))) :
    delta0 qS (forgeRep repR repQ evenR e gQ) slots =
      signCoeff evenR * delta0 qS repR slots + e * gQ * delta0 qS repQ slots := by
  unfold delta0
  rw [Extraction.forgeRep_coeff hlen]
  generalize List.range qS = l
  induction l with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    cases (slots[j]?).getD none with
    | none => dsimp only; linear_combination ih
    | some eq =>
      dsimp only
      rw [Extraction.forgeRep_coeff hlen]
      linear_combination ih

/-- **Main deterministic rank theorem (`nondeg_of_win_and_not_bad`)**:
Under `GuardInv`, any forgery entry `(tsStar, tgStar)` with `pk1 ∈ tgStar.L`
and `(tgStar.L, mStar) ∉ signed` produces a non-degenerate Schur linear system
`NonDeg qS (tsigRepF C tsStar tgStar) slots`. -/
theorem nondeg_of_win_and_not_bad {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E X M)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List E × M)}
    {tsStar : TsigEntry n E X M} {tgStar : TaggEntry n E X M}
    {xR : X} {mStar : M}
    (hinv : GuardInv C qS pk1 taggs tnons tsigs hsig linForms slots signed)
    (htsMem : tsStar ∈ tsigs)
    (htgMem : tgStar ∈ taggs)
    (htgQ0 : tgStar.Q ≠ 0)
    (hxQ : C.x tgStar.Q = C.x tsStar.Q)
    (hdom : tsStar.dom = (xR, C.x tgStar.Q, mStar))
    (hpkIn : pk1 ∈ tgStar.L)
    (hnotSigned : (tgStar.L, mStar) ∉ signed) :
    NonDeg qS (tsigRepF C tsStar tgStar) slots := by
  by_contra hdeg
  have hd0 : delta0 qS (tsigRepF C tsStar tgStar) slots = 0 := by
    by_contra h; exact hdeg (Or.inl h)
  have hdSlot : ∀ j < qS, deltaSlot (tsigRepF C tsStar tgStar) slots j = 0 := by
    intro j hj; by_contra h; exact hdeg (Or.inr (Or.inl ⟨j, hj, h⟩))
  have hinact : ∀ j < qS, (slots[j]?).getD none = none →
      (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) = 0 ∧
        (tsigRepF C tsStar tgStar).coeff (2 + 2 * j) = 0 := by
    intro j hj hs
    refine ⟨?_, ?_⟩ <;> (by_contra h; exact hdeg (Or.inr (Or.inr ⟨j, hj, hs, by tauto⟩)))
  have hfindTgStar := taggs_find?_eq_some C hinv.tagg_x_inj htgMem htgQ0 hxQ
  obtain ⟨hrRLen, hmt, hfaEq, htsRest⟩ := hinv.tsig_props tsStar htsMem
  obtain ⟨hrQLen, hfbEq, _⟩ := hinv.tagg_props tgStar htgMem
  have hmtEq : tsStar.matchedTagg = some tgStar := hmt.trans hfindTgStar
  obtain ⟨hnoCancelQ, hratQR, hformDMem⟩ := htsRest tgStar hmtEq
  have hlenEq : tsStar.repR.betas.length = tgStar.repQ.betas.length :=
    hrRLen.trans hrQLen.symm
  have hdomNe : ∀ tg ∈ taggs, tg.Q ≠ 0 → ∀ m, (tg.L, m) ∈ signed →
      ∀ r, (r, C.x tg.Q, m) ≠ tsStar.dom := by
    intro tg htg hq0 m hsigPair r heq
    rw [hdom] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, hxeq, hmeq⟩ := heq
    have htgEq := hinv.tagg_x_inj tg htg tgStar htgMem hq0 htgQ0 hxeq
    subst htgEq hmeq
    exact hnotSigned hsigPair
  have hactiveF : ∀ j < qS, (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        (tsigRepF C tsStar tgStar).coeff (2 + 2 * j) -
          eq.b * (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) = 0 := by
    intro j hj hrf1
    cases hs : (slots[j]?).getD none with
    | none => exact (hrf1 (hinact j hj hs).1).elim
    | some eq =>
      have hds := hdSlot j hj
      unfold deltaSlot at hds
      rw [hs] at hds
      exact ⟨eq, rfl, hds⟩
  have hactiveQ : ∀ j < qS, tgStar.repQ.coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        tgStar.repQ.coeff (2 + 2 * j) -
          eq.b * tgStar.repQ.coeff (1 + 2 * j) = 0 := by
    intro j hj hq1
    have hrf1 := hnoCancelQ j hj hq1
    obtain ⟨eq, hs, hrfRat⟩ := hactiveF j hj hrf1
    obtain ⟨_, _, tn, htn, _, _, _, hbeq, _⟩ := hinv.slots_ok j hj eq hs
    rw [← hbeq] at hrfRat
    refine ⟨eq, hs, ?_⟩
    rw [← hbeq]
    exact (hratQR tn htn j hj hrf1 hrfRat).2
  have hactiveR : ∀ j < qS, tsStar.repR.coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        tsStar.repR.coeff (2 + 2 * j) -
          eq.b * tsStar.repR.coeff (1 + 2 * j) = 0 := by
    intro j hj hr1
    have hrf1 : (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) ≠ 0 := by
      by_contra hrf0
      have hq0 : tgStar.repQ.coeff (1 + 2 * j) = 0 := by
        by_contra hq1
        exact hnoCancelQ j hj hq1 hrf0
      have hc := Extraction.forgeRep_coeff hlenEq (C.hasEvenY tsStar.R) tsStar.e
        (signCoeff (C.hasEvenY tgStar.Q)) (1 + 2 * j)
      change (forgeRep tsStar.repR tgStar.repQ (C.hasEvenY tsStar.R) tsStar.e
        (signCoeff (C.hasEvenY tgStar.Q))).coeff (1 + 2 * j) = 0 at hrf0
      rw [hc, hq0, mul_zero, add_zero] at hrf0
      set eps := signCoeff (n := n) (C.hasEvenY tsStar.R)
      have hsq := Extraction.signCoeff_sq (n := n) (C.hasEvenY tsStar.R)
      have : tsStar.repR.coeff (1 + 2 * j) = 0 := by
        calc tsStar.repR.coeff (1 + 2 * j)
            = (eps * eps) * tsStar.repR.coeff (1 + 2 * j) := by rw [hsq, one_mul]
          _ = eps * (eps * tsStar.repR.coeff (1 + 2 * j)) := by ring
          _ = eps * 0 := by rw [hrf0]
          _ = 0 := mul_zero _
      exact hr1 this
    obtain ⟨eq, hs, hrfRat⟩ := hactiveF j hj hrf1
    obtain ⟨_, _, tn, htn, _, _, _, hbeq, _⟩ := hinv.slots_ok j hj eq hs
    rw [← hbeq] at hrfRat
    refine ⟨eq, hs, ?_⟩
    rw [← hbeq]
    exact (hratQR tn htn j hj hrf1 hrfRat).1
  obtain ⟨hnotDomA, hresA, hevalA⟩ := rawLinTerms_eval_eq_delta0 C
    hinv.tagg_x_inj hinv.tnon_b_nodup hinv.slots_ok hdomNe hactiveR
  obtain ⟨hnotDomB, hresB, hevalB⟩ := rawLinTerms_eval_eq_delta0 C
    hinv.tagg_x_inj hinv.tnon_b_nodup hinv.slots_ok hdomNe hactiveQ
  rw [← hfaEq] at hnotDomA hresA hevalA
  rw [← hfbEq] at hnotDomB hresB hevalB
  set eps := signCoeff (n := n) (C.hasEvenY tsStar.R)
  set gQ := signCoeff (n := n) (C.hasEvenY tgStar.Q)
  set formD := LinForm.scaleAdd eps tsStar.formA (tsStar.e * gQ) tgStar.formB
  have hmemD : formD ∈ linForms := hformDMem hpkIn hnotDomA hnotDomB
  have hresD : formD.isResolved hsig = true :=
    LinForm.scaleAdd_isResolved_of_both hresA hresB
  have hnzD : formD.eval hsig ≠ 0 := (hinv.linForms_ok formD hmemD).2 hresD
  have heqD : formD.eval hsig = delta0 qS (tsigRepF C tsStar tgStar) slots := by
    rw [LinForm.scaleAdd_eval, hevalA, hevalB, tsigRepF,
      delta0_forgeRep hlenEq]
  exact hnzD (heqD.trans hd0)

end Guards

end Taproot.MuSig2EUF.Guards

