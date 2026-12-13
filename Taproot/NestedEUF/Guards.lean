import Taproot.NestedEUF.Game
import Taproot.MuSig2EUF.Extraction
import Taproot.MuSig2EUF.Guards

/-!
# Nested bad-event guards (`CheckTagg`, `CheckTnonInt`, `CheckTnon`, `CheckTsig`)

Nested analogue of `Taproot.MuSig2EUF.Guards` for the tree EUF reduction
(ePrint 2026/223). Reuses flat `LinForm` algebra. Table entry types live here so
`ReductionDefs` can import the checks without a cycle.

`GuardInv` is the timestampless relational invariant under `bad = false`.
Step preservation and non-degeneracy land in later commits.
-/

namespace Taproot.NestedEUF.Guards

open Curve BIP340 MuSig2
open AOMDL (AlgRep)
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom)
open Taproot.MuSig2EUF.Extraction
  (SessionEq signCoeff signCoeff_sq forgeRep forgeRep_coeff)
open Taproot.MuSig2EUF.Guards
  (LinForm lookupTbl inTbl lookupTbl_cons_eq lookupTbl_cons_ne inTbl_eq_false_ne)

/-! ## Recorded tables -/

/-- Recorded key aggregation: key list, aggregate point, coefficients, canonical key
representations, and the canonical representation of the aggregate. -/
structure TaggEntry (n : ℕ) (E : Type) where
  L : List E
  Q : E
  coefs : List (ZMod n)
  keyReps : List (AlgRep (ZMod n))
  repQ : AlgRep (ZMod n)

/-- Recorded intermediate nonce hash on `(R₁, R₂, Q)` (paper `Tnon`, no message). -/
structure TnonIntEntry (n : ℕ) (E : Type) where
  R1 : E
  R2 : E
  Q : E
  b : ZMod n

/-- Recorded root nonce hash on `(R₁, R₂, Q, m)` (paper `Tnon`, with message). -/
structure TnonEntry (n : ℕ) (E M : Type) where
  R1 : E
  R2 : E
  Q : E
  m : M
  b : ZMod n

/-- Recorded signature challenge, with the representation of `R` from its first query. -/
structure TsigEntry (n : ℕ) (E X M : Type) where
  dom : HsigDom X M
  R : E
  Q : E
  repR : AlgRep (ZMod n)
  e : ZMod n

/-- Product-table entry keyed by the session nonce-hash product `b̌` (paper `Tprod`). -/
structure TprodEntry (n : ℕ) where
  bCheck : ZMod n

/-! ## Helpers -/

section Helpers

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

instance : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩

/-- Coefficient of `pk1` in `tg.L`, or `0` if absent. -/
def TaggEntry.aHonest (tg : TaggEntry n E) (pk1 : E) : ZMod n :=
  match tg.L.findIdx? (fun P => decide (P = pk1)) with
  | none => 0
  | some i => (tg.coefs[i]?).getD 0

/-- Honest key used by one level of a recorded nested signing tree. -/
def nestedHonestKey (pk1 : E) (tgs : List (TaggEntry n E)) (d : ℕ) : E :=
  if d + 1 = tgs.length then pk1 else ((tgs[d + 1]?).map (·.Q)).getD 0

/-- Product of honest aggregation coefficients across a recorded signing tree. -/
def nestedAProd (pk1 : E) (tgs : List (TaggEntry n E)) : ZMod n :=
  ((List.range tgs.length).map fun d =>
    ((tgs[d]?).map fun tg => tg.aHonest (nestedHonestKey pk1 tgs d)).getD 0).prod

/-- Recorded aggregate entries follow every level of a nested signing tree. -/
structure NestedTaggs (pk1 : E) (taggs : List (TaggEntry n E))
    (tree : List (List E)) (tgs : List (TaggEntry n E)) : Prop where
  aligned : List.Forall₂ (fun L tg => tg.L = L ∧ tg ∈ taggs) tree tgs
  deepest : pk1 ∈ (tree[tree.length - 1]?).getD []
  chain : ∀ d < tree.length - 1,
    ((tgs[d + 1]?).map (·.Q)).getD 0 ∈ (tree[d]?).getD []

omit [Fact n.Prime] [DecidableEq E] in
theorem NestedTaggs.mono {pk1 : E} {taggs taggs' : List (TaggEntry n E)}
    {tree : List (List E)} {tgs : List (TaggEntry n E)}
    (hsub : ∀ tg ∈ taggs, tg ∈ taggs')
    (h : NestedTaggs pk1 taggs tree tgs) :
    NestedTaggs pk1 taggs' tree tgs :=
  { aligned := h.aligned.imp fun _ tg htg => ⟨htg.1, hsub tg htg.2⟩
    deepest := h.deepest
    chain := h.chain }

omit [Fact n.Prime] [DecidableEq E] in
private theorem forall2_tagg_eq {taggs : List (TaggEntry n E)}
    (hnd : (taggs.map (·.L)).Nodup) {tree : List (List E)}
    {tgs tgs' : List (TaggEntry n E)}
    (h1 : List.Forall₂ (fun L tg => tg.L = L ∧ tg ∈ taggs) tree tgs)
    (h2 : List.Forall₂ (fun L tg => tg.L = L ∧ tg ∈ taggs) tree tgs') :
    tgs = tgs' := by
  induction h1 generalizing tgs' with
  | nil => cases h2; rfl
  | cons hx hxs ih =>
    cases h2 with
    | cons hy hys =>
      have hEq := List.inj_on_of_nodup_map hnd hx.2 hy.2 (hx.1.trans hy.1.symm)
      subst hEq
      rw [ih hys]

omit [Fact n.Prime] [DecidableEq E] in
theorem NestedTaggs.tgs_eq {pk1 : E} {taggs : List (TaggEntry n E)}
    {tree : List (List E)} {tgs tgs' : List (TaggEntry n E)}
    (hnd : (taggs.map (·.L)).Nodup)
    (h : NestedTaggs pk1 taggs tree tgs) (h' : NestedTaggs pk1 taggs tree tgs') :
    tgs = tgs' :=
  forall2_tagg_eq hnd h.aligned h'.aligned

/-- Combined `repF` of a `TsigEntry` against a matched aggregate. -/
def tsigRepF (ts : TsigEntry n E X M) (tg : TaggEntry n E) : AlgRep (ZMod n) :=
  forgeRep ts.repR tg.repQ (C.hasEvenY ts.R) ts.e (signCoeff (C.hasEvenY tg.Q))

/-- Effective commitment point of a root `TnonEntry`. -/
def TnonEntry.effR (tn : TnonEntry n E M) : E :=
  let R' := tn.R1 + tn.b.val • tn.R2
  if R' = 0 then C.G else R'

/-- Effective commitment point of an intermediate `TnonIntEntry`. -/
def TnonIntEntry.effR (tn : TnonIntEntry n E) : E :=
  let R' := tn.R1 + tn.b.val • tn.R2
  if R' = 0 then C.G else R'

/-- Find the unique `TaggEntry` matching `x(Q)` if any. -/
def matchedTaggOf (taggs : List (TaggEntry n E)) (Q : E) :
    Option (TaggEntry n E) :=
  taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ C.x tg.Q = C.x Q))

/-- Key list `L` either directly contains `pk1` or transitively contains the nonzero
aggregate key `tg.Q` of a recorded entry whose key list has an honest key. -/
def hasHonestKey (pk1 : E) (taggs : List (TaggEntry n E)) (L : List E) : Bool :=
  match taggs with
  | [] => decide (pk1 ∈ L)
  | tg :: rest =>
    hasHonestKey pk1 rest L ||
      (decide (tg.Q ≠ 0 ∧ tg.Q ∈ L) && hasHonestKey pk1 rest tg.L)

omit [Fact n.Prime] in
theorem hasHonestKey_of_mem {pk1 : E} {taggs : List (TaggEntry n E)} {L : List E}
    (h : pk1 ∈ L) : hasHonestKey pk1 taggs L = true := by
  induction taggs with
  | nil => simp [hasHonestKey, h]
  | cons tg rest ih => simp [hasHonestKey, ih]

omit [Fact n.Prime] in
theorem hasHonestKey_of_depth_two {pk1 : E} {taggs : List (TaggEntry n E)} {L : List E}
    {tg1 : TaggEntry n E} (htg1 : tg1 ∈ taggs) (hpk : pk1 ∈ tg1.L)
    (hq0 : tg1.Q ≠ 0) (hqIn : tg1.Q ∈ L) :
    hasHonestKey pk1 taggs L = true := by
  induction taggs with
  | nil => cases htg1
  | cons tg rest ih =>
    unfold hasHonestKey
    rw [Bool.or_eq_true]
    rcases List.mem_cons.mp htg1 with rfl | hrest
    · right
      simp [hq0, hqIn, hasHonestKey_of_mem hpk]
    · left
      exact ih hrest

omit [Fact n.Prime] in
theorem hasHonestKey_cons_of_not_mem {pk1 : E} {tgNew : TaggEntry n E}
    {taggs : List (TaggEntry n E)} {L : List E}
    (hnot : tgNew.Q ≠ 0 → tgNew.Q ∉ L) :
    hasHonestKey pk1 (tgNew :: taggs) L = hasHonestKey pk1 taggs L := by
  have hf : decide (tgNew.Q ≠ 0 ∧ tgNew.Q ∈ L) = false := by
    rw [decide_eq_false_iff_not]
    rintro ⟨hq0, hmem⟩
    exact hnot hq0 hmem
  simp only [hasHonestKey, hf, Bool.false_and, Bool.or_false]

omit [Fact n.Prime] in
theorem hasHonestKey_mono_cons {pk1 : E} {tgNew : TaggEntry n E}
    {taggs : List (TaggEntry n E)} {L : List E}
    (h : hasHonestKey pk1 taggs L = true) :
    hasHonestKey pk1 (tgNew :: taggs) L = true := by
  simp [hasHonestKey, h]

omit [Fact n.Prime] in
theorem hasHonestKey_of_mem_step {pk1 : E} {taggs : List (TaggEntry n E)} {L : List E}
    {tg1 : TaggEntry n E}
    (hdag : taggs.Pairwise (fun tgNew tgOld => tgNew.Q ≠ 0 → tgNew.Q ∉ tgOld.L))
    (hnoSelf : ∀ tg ∈ taggs, tg.Q ≠ 0 → tg.Q ∉ tg.L)
    (htg1 : tg1 ∈ taggs) (hq0 : tg1.Q ≠ 0) (hqIn : tg1.Q ∈ L)
    (hsub : hasHonestKey pk1 taggs tg1.L = true) :
    hasHonestKey pk1 taggs L = true := by
  induction taggs with
  | nil => cases htg1
  | cons tg rest ih =>
    rw [List.pairwise_cons] at hdag
    have hnoSelfRest : ∀ t ∈ rest, t.Q ≠ 0 → t.Q ∉ t.L :=
      fun t ht => hnoSelf t (List.mem_cons_of_mem _ ht)
    rcases List.mem_cons.mp htg1 with rfl | hrest
    · have hsubRest : hasHonestKey pk1 rest tg1.L = true := by
        rw [hasHonestKey_cons_of_not_mem (hnoSelf tg1 List.mem_cons_self)] at hsub
        exact hsub
      simp only [hasHonestKey, Bool.or_eq_true]
      right
      simp [hq0, hqIn, hsubRest]
    · have hsubRest : hasHonestKey pk1 rest tg1.L = true := by
        rw [hasHonestKey_cons_of_not_mem (hdag.1 tg1 hrest)] at hsub
        exact hsub
      exact hasHonestKey_mono_cons (ih hdag.2 hnoSelfRest hrest hsubRest)

omit [Fact n.Prime] in
/-- If `L` is chain-honest and does not contain `pk1`, some recorded aggregate
`tg.Q ∈ L` carries honesty on `tg.L`. -/
theorem exists_tagg_of_hasHonestKey {pk1 : E} {taggs : List (TaggEntry n E)} {L : List E}
    (h : hasHonestKey pk1 taggs L = true) (hnot : pk1 ∉ L) :
    ∃ tg ∈ taggs, tg.Q ≠ 0 ∧ tg.Q ∈ L ∧ hasHonestKey pk1 taggs tg.L = true := by
  induction taggs with
  | nil =>
    simp only [hasHonestKey, decide_eq_true_eq] at h
    exact (hnot h).elim
  | cons tg rest ih =>
    simp only [hasHonestKey, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hrest | ⟨⟨hq0, hqIn⟩, hsub⟩
    · obtain ⟨tg', hmem', hq0', hqIn', hhon'⟩ := ih hrest
      exact ⟨tg', List.mem_cons_of_mem _ hmem', hq0', hqIn', hasHonestKey_mono_cons hhon'⟩
    · refine ⟨tg, List.mem_cons_self, hq0, hqIn, ?_⟩
      simp only [hasHonestKey, hsub, Bool.true_or]

/-- Product of `b` values across a sublist of intermediate nonce entries. -/
def sublistProd (S : List (TnonIntEntry n E)) : ZMod n :=
  (S.map (·.b)).prod

@[simp]
theorem sublistProd_nil : sublistProd ([] : List (TnonIntEntry n E)) = 1 := rfl

@[simp]
theorem sublistProd_cons (ti : TnonIntEntry n E) (S : List (TnonIntEntry n E)) :
    sublistProd (ti :: S) = ti.b * sublistProd S := rfl

/-- Explain session-nonce ratio `b̌` as `tn.b * sublistProd S` for `tn ∈ tnons`
and `S ∈ tnonInts.sublists`. -/
def findLinBSlot (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (bCand : ZMod n) : Option (TnonEntry n E M × List (TnonIntEntry n E)) :=
  match tnons.find? (fun tn =>
      decide (tnonInts.sublists.any (fun S => decide (tn.b * sublistProd S = bCand)))) with
  | none => none
  | some tn =>
    match tnonInts.sublists.find? (fun S => decide (tn.b * sublistProd S = bCand)) with
    | none => none
    | some S => some (tn, S)

/-- Honest coefficient weight for one `rawLinStep` slot (nested `∏ a_{1,d}` times root `g`). -/
def rawLinHonestWeight (pk1 : E) (taggs : List (TaggEntry n E))
    (tn : TnonEntry n E M) (S : List (TnonIntEntry n E)) : Option (ZMod n) :=
  match matchedTaggOf C taggs tn.Q with
  | none => none
  | some tg0 =>
    let tgsTail := taggs.filter fun tg =>
      S.any fun ti => decide (tg.Q ≠ 0 ∧ C.x tg.Q = C.x ti.Q)
    some (nestedAProd pk1 (tg0 :: tgsTail) * signCoeff (C.hasEvenY tg0.Q))

/-- Single-slot step of `rawLinTerms` against `tnons` and intermediate `tnonInts`. -/
def rawLinStep (pk1 : E) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (rep : AlgRep (ZMod n)) (j : ℕ) : Option (HsigDom X M × ZMod n) :=
  let c1 := rep.coeff (1 + 2 * j)
  if c1 = 0 then none
  else
    let bCand := rep.coeff (2 + 2 * j) / c1
    match findLinBSlot tnonInts tnons bCand with
    | none => none
    | some (tn, S) =>
      match rawLinHonestWeight C pk1 taggs tn S with
      | none => none
      | some wHonest =>
        let R := tn.effR C
        match matchedTaggOf C taggs tn.Q with
        | none => none
        | some tg =>
          let dom : HsigDom X M := (C.x R, C.x tg.Q, tn.m)
          let c := signCoeff (C.hasEvenY R) * wHonest
          some (dom, -(c1 * c))

theorem findLinBSlot_cons_tnon {tnNew : TnonEntry n E M} {tnons : List (TnonEntry n E M)}
    {tnonInts : List (TnonIntEntry n E)} {bCand : ZMod n}
    (hprod : ∀ S ∈ tnonInts.sublists, tnNew.b * sublistProd S ≠ bCand) :
    findLinBSlot tnonInts (tnNew :: tnons) bCand = findLinBSlot tnonInts tnons bCand := by
  unfold findLinBSlot
  have hnoAny : tnonInts.sublists.any (fun S => decide (tnNew.b * sublistProd S = bCand)) = false := by
    rw [List.any_eq_false]
    intro S hS
    simp [hprod S hS]
  have hf :
      (tnNew :: tnons).find? (fun t =>
          decide (tnonInts.sublists.any (fun S => decide (t.b * sublistProd S = bCand)))) =
        tnons.find? (fun t =>
          decide (tnonInts.sublists.any (fun S => decide (t.b * sublistProd S = bCand)))) := by
    rw [List.find?_cons]
    simp [hnoAny]
  simp only [hf]

private theorem sublists_cons_any_eq {α : Type} (a : α) (l : List α) (p : List α → Bool)
    (hnew : ∀ S ∈ l.sublists, p (a :: S) = false) :
    (a :: l).sublists.any p = l.sublists.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨S, hS, hp⟩
    rw [List.mem_sublists] at hS
    cases hS with
    | cons _ hsub => exact ⟨S, List.mem_sublists.mpr hsub, hp⟩
    | cons_cons _ hsub =>
      rename_i S'
      rw [hnew S' (List.mem_sublists.mpr hsub)] at hp
      cases hp
  · rintro ⟨S, hS, hp⟩
    exact ⟨S, List.mem_sublists.mpr (List.Sublist.cons _ (List.mem_sublists.mp hS)), hp⟩

private theorem find?_flatMap_pair {α : Type} (a : α) (ls : List (List α)) (p : List α → Bool)
    (hnew : ∀ S ∈ ls, p (a :: S) = false) :
    (ls.flatMap fun x => [x, a :: x]).find? p = ls.find? p := by
  induction ls with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.find?_cons]
    cases hp : p hd with
    | true => rfl
    | false =>
      rw [hnew hd List.mem_cons_self]
      exact ih (fun S hS => hnew S (List.mem_cons_of_mem _ hS))

private theorem sublists_cons_find?_eq {α : Type} (a : α) (l : List α) (p : List α → Bool)
    (hnew : ∀ S ∈ l.sublists, p (a :: S) = false) :
    (a :: l).sublists.find? p = l.sublists.find? p := by
  rw [List.sublists_cons]
  exact find?_flatMap_pair a l.sublists p hnew

theorem findLinBSlot_cons_tnonInt {tiNew : TnonIntEntry n E}
    {tnonInts : List (TnonIntEntry n E)} {tnons : List (TnonEntry n E M)} {bCand : ZMod n}
    (h : ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists,
      tn.b * (tiNew.b * sublistProd S) ≠ bCand) :
    findLinBSlot (tiNew :: tnonInts) tnons bCand =
      findLinBSlot tnonInts tnons bCand := by
  unfold findLinBSlot
  have hfind :
      tnons.find? (fun tn =>
          decide ((tiNew :: tnonInts).sublists.any
            (fun S => decide (tn.b * sublistProd S = bCand)))) =
        tnons.find? (fun tn =>
          decide (tnonInts.sublists.any
            (fun S => decide (tn.b * sublistProd S = bCand)))) := by
    induction tnons with
    | nil => rfl
    | cons hd tl ih =>
      have hhd : ∀ S ∈ tnonInts.sublists,
          decide (hd.b * sublistProd (tiNew :: S) = bCand) = false := by
        intro S hS
        exact decide_eq_false (h hd List.mem_cons_self S hS)
      have htl : ∀ tn ∈ tl, ∀ S ∈ tnonInts.sublists,
          tn.b * (tiNew.b * sublistProd S) ≠ bCand :=
        fun tn htn => h tn (List.mem_cons_of_mem _ htn)
      rw [List.find?_cons, List.find?_cons, sublists_cons_any_eq tiNew tnonInts _ hhd]
      cases decide (tnonInts.sublists.any (fun S => decide (hd.b * sublistProd S = bCand)) = true) with
      | true => rfl
      | false => exact ih htl
  rw [hfind]
  cases h2 : tnons.find? (fun tn =>
      decide (tnonInts.sublists.any (fun S => decide (tn.b * sublistProd S = bCand)))) with
  | none => rfl
  | some tn =>
    have htnMem : tn ∈ tnons := List.mem_of_find?_eq_some h2
    have hfind2 := sublists_cons_find?_eq tiNew tnonInts
      (fun S => decide (tn.b * sublistProd S = bCand))
      (fun S hS => by rw [sublistProd_cons]; exact decide_eq_false (h tn htnMem S hS))
    simp only [hfind2]

theorem findLinBSlot_some_mem_tnon {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {bCand : ZMod n}
    {tn : TnonEntry n E M} {S : List (TnonIntEntry n E)}
    (h : findLinBSlot tnonInts tnons bCand = some (tn, S)) : tn ∈ tnons := by
  unfold findLinBSlot at h
  cases h1 : tnons.find? (fun t =>
      decide (tnonInts.sublists.any (fun S => decide (t.b * sublistProd S = bCand)))) with
  | none => rw [h1] at h; cases h
  | some ht =>
    rw [h1] at h
    dsimp only at h
    cases h2 : tnonInts.sublists.find? (fun S => decide (ht.b * sublistProd S = bCand)) with
    | none => rw [h2] at h; cases h
    | some S' =>
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact List.mem_of_find?_eq_some h1

theorem findLinBSlot_some_mem_sublists {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {bCand : ZMod n}
    {tn : TnonEntry n E M} {S : List (TnonIntEntry n E)}
    (h : findLinBSlot tnonInts tnons bCand = some (tn, S)) : S ∈ tnonInts.sublists := by
  unfold findLinBSlot at h
  cases h1 : tnons.find? (fun t =>
      decide (tnonInts.sublists.any (fun S => decide (t.b * sublistProd S = bCand)))) with
  | none => rw [h1] at h; cases h
  | some ht =>
    rw [h1] at h
    dsimp only at h
    cases h2 : tnonInts.sublists.find? (fun S => decide (ht.b * sublistProd S = bCand)) with
    | none => rw [h2] at h; cases h
    | some S' =>
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact List.mem_of_find?_eq_some h2

theorem findLinBSlot_some_eq {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {bCand : ZMod n}
    {tn : TnonEntry n E M} {S : List (TnonIntEntry n E)}
    (h : findLinBSlot tnonInts tnons bCand = some (tn, S)) :
    tn.b * sublistProd S = bCand := by
  unfold findLinBSlot at h
  cases h1 : tnons.find? (fun t =>
      decide (tnonInts.sublists.any (fun S => decide (t.b * sublistProd S = bCand)))) with
  | none => rw [h1] at h; cases h
  | some ht =>
    rw [h1] at h
    dsimp only at h
    cases h2 : tnonInts.sublists.find? (fun S => decide (ht.b * sublistProd S = bCand)) with
    | none => rw [h2] at h; cases h
    | some S' =>
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact of_decide_eq_true (List.find?_some
        (p := fun S'' : List (TnonIntEntry n E) =>
          decide (ht.b * sublistProd S'' = bCand)) h2)

theorem findLinBSlot_none_ne {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {bCand : ZMod n}
    (h : findLinBSlot tnonInts tnons bCand = none) :
    ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists, tn.b * sublistProd S ≠ bCand := by
  intro tn htn S hS heq
  unfold findLinBSlot at h
  cases h1 : tnons.find? (fun t =>
      decide (tnonInts.sublists.any (fun S => decide (t.b * sublistProd S = bCand)))) with
  | none =>
    have hany : tnonInts.sublists.any
        (fun S' => decide (tn.b * sublistProd S' = bCand)) = true :=
      List.any_eq_true.mpr ⟨S, hS, decide_eq_true heq⟩
    exact absurd (decide_eq_true hany) (List.find?_eq_none.mp h1 tn htn)
  | some ht =>
    rw [h1] at h
    dsimp only at h
    cases h2 : tnonInts.sublists.find? (fun S => decide (ht.b * sublistProd S = bCand)) with
    | none =>
      have hpred := of_decide_eq_true (List.find?_some
        (p := fun t : TnonEntry n E M =>
          decide (tnonInts.sublists.any (fun S => decide (t.b * sublistProd S = bCand)))) h1)
      rw [List.any_eq_true] at hpred
      obtain ⟨S', hS', heq'⟩ := hpred
      exact absurd (decide_eq_true (of_decide_eq_true heq')) (List.find?_eq_none.mp h2 S' hS')
    | some S' =>
      rw [h2] at h
      cases h

theorem findLinBSlot_eq_some {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {tn : TnonEntry n E M} {S : List (TnonIntEntry n E)}
    (htn : tn ∈ tnons) (hS : S ∈ tnonInts.sublists)
    (hinj : ∀ tn1 ∈ tnons, ∀ S1 ∈ tnonInts.sublists,
      ∀ tn2 ∈ tnons, ∀ S2 ∈ tnonInts.sublists,
        tn1.b * sublistProd S1 = tn2.b * sublistProd S2 → tn1 = tn2 ∧ S1 = S2) :
    findLinBSlot tnonInts tnons (tn.b * sublistProd S) = some (tn, S) := by
  unfold findLinBSlot
  have hf1 : tnons.find? (fun tn' =>
      decide (tnonInts.sublists.any
        (fun S' => decide (tn'.b * sublistProd S' = tn.b * sublistProd S)))) = some tn := by
    cases h : tnons.find? (fun tn' =>
        decide (tnonInts.sublists.any
          (fun S' => decide (tn'.b * sublistProd S' = tn.b * sublistProd S)))) with
    | none =>
      exfalso
      have hany : tnonInts.sublists.any
          (fun S' => decide (tn.b * sublistProd S' = tn.b * sublistProd S)) = true :=
        List.any_eq_true.mpr ⟨S, hS, decide_eq_true rfl⟩
      exact absurd (decide_eq_true hany) (List.find?_eq_none.mp h tn htn)
    | some tn' =>
      have htn'Mem := List.mem_of_find?_eq_some h
      have hpred := of_decide_eq_true (List.find?_some
        (p := fun tn' : TnonEntry n E M =>
          decide (tnonInts.sublists.any
            (fun S' => decide (tn'.b * sublistProd S' = tn.b * sublistProd S)))) h)
      rw [List.any_eq_true] at hpred
      obtain ⟨S', hS', heq⟩ := hpred
      have htnEq := (hinj tn' htn'Mem S' hS' tn htn S hS (of_decide_eq_true heq)).1
      rw [htnEq]
  have hf2 : tnonInts.sublists.find?
      (fun S' => decide (tn.b * sublistProd S' = tn.b * sublistProd S)) = some S := by
    cases h : tnonInts.sublists.find?
        (fun S' => decide (tn.b * sublistProd S' = tn.b * sublistProd S)) with
    | none =>
      exfalso
      exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp h S hS)
    | some S' =>
      have hS'Mem := List.mem_of_find?_eq_some h
      have heq := of_decide_eq_true (List.find?_some
        (p := fun S' : List (TnonIntEntry n E) =>
          decide (tn.b * sublistProd S' = tn.b * sublistProd S)) h)
      have hSEq := (hinj tn htn S' hS'Mem tn htn S hS heq).2
      rw [hSEq]
  rw [hf1]
  simp only [hf2]

theorem rawLinStep_eq_of_findLinBSlot {pk1 : E} {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)} {tnons : List (TnonEntry n E M)}
    {rep : AlgRep (ZMod n)} {j : ℕ} {slot : TnonEntry n E M × List (TnonIntEntry n E)}
    (hc1 : rep.coeff (1 + 2 * j) ≠ 0)
    (hslot : findLinBSlot tnonInts tnons (rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j)) =
        some slot) :
    rawLinStep C pk1 taggs tnonInts tnons rep j =
      match rawLinHonestWeight C pk1 taggs slot.1 slot.2 with
      | none => none
      | some wHonest =>
        let R := slot.1.effR C
        match matchedTaggOf C taggs slot.1.Q with
        | none => none
        | some tg =>
          some ((C.x R, C.x tg.Q, slot.1.m),
            -(rep.coeff (1 + 2 * j) * (signCoeff (C.hasEvenY R) * wHonest))) := by
  unfold rawLinStep
  simp [hc1, hslot]

/-- Raw `(dom, weight)` terms predicted from `rep`'s session-nonce ratios. -/
def rawLinTerms (pk1 : E) (qS : ℕ) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (rep : AlgRep (ZMod n)) : List (HsigDom X M × ZMod n) :=
  (List.range qS).filterMap (rawLinStep C pk1 taggs tnonInts tnons rep)

/-- Canonical formal `LinForm` predicting `delta0 qS rep slots` over `Hsig`. -/
def buildLinForm (pk1 : E) (qS : ℕ) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (rep : AlgRep (ZMod n)) : LinForm (HsigDom X M) n :=
  LinForm.mkCanon (rep.coeff 0) (rawLinTerms C pk1 qS taggs tnonInts tnons rep)

/-- Every slot `j < qS` where `rep.coeff (1 + 2 * j) ≠ 0` has its ratio
`rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j)` matched by `findLinBSlot`. -/
def allRatiosMatched (qS : ℕ) (tnonInts : List (TnonIntEntry n E))
    (tnons : List (TnonEntry n E M)) (rep : AlgRep (ZMod n)) : Bool :=
  (List.range qS).all fun j =>
    let c1 := rep.coeff (1 + 2 * j)
    decide (c1 = 0) || (findLinBSlot tnonInts tnons (rep.coeff (2 + 2 * j) / c1)).isSome

theorem allRatiosMatched_cons_tnon {qS : ℕ} {tnNew : TnonEntry n E M}
    {tnonInts : List (TnonIntEntry n E)} {tnons : List (TnonEntry n E M)}
    {rep : AlgRep (ZMod n)}
    (h : ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 → ∀ S ∈ tnonInts.sublists,
      rep.coeff (2 + 2 * j) - (tnNew.b * sublistProd S) * rep.coeff (1 + 2 * j) ≠ 0) :
    allRatiosMatched qS tnonInts (tnNew :: tnons) rep =
      allRatiosMatched qS tnonInts tnons rep := by
  unfold allRatiosMatched
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hjlt : j < qS := List.mem_range.mp hj
  by_cases hc1 : rep.coeff (1 + 2 * j) = 0
  · simp [hc1]
  · simp only [hc1, decide_false, Bool.false_or]
    rw [findLinBSlot_cons_tnon]
    intro S hS heq
    apply h j hjlt hc1 S hS
    have : rep.coeff (2 + 2 * j) = (tnNew.b * sublistProd S) * rep.coeff (1 + 2 * j) := by
      rw [heq, div_mul_cancel₀ _ hc1]
    exact sub_eq_zero.mpr this

theorem allRatiosMatched_cons_tnonInt {qS : ℕ} {tiNew : TnonIntEntry n E}
    {tnonInts : List (TnonIntEntry n E)} {tnons : List (TnonEntry n E M)}
    {rep : AlgRep (ZMod n)}
    (h : ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 → ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists,
      rep.coeff (2 + 2 * j) - (tn.b * (tiNew.b * sublistProd S)) * rep.coeff (1 + 2 * j) ≠ 0) :
    allRatiosMatched qS (tiNew :: tnonInts) tnons rep =
      allRatiosMatched qS tnonInts tnons rep := by
  unfold allRatiosMatched
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hjlt : j < qS := List.mem_range.mp hj
  by_cases hc1 : rep.coeff (1 + 2 * j) = 0
  · simp [hc1]
  · simp only [hc1, decide_false, Bool.false_or]
    rw [findLinBSlot_cons_tnonInt]
    intro tn htn S hS heq
    apply h j hjlt hc1 tn htn S hS
    have : rep.coeff (2 + 2 * j) = (tn.b * (tiNew.b * sublistProd S)) * rep.coeff (1 + 2 * j) := by
      rw [heq, div_mul_cancel₀ _ hc1]
    exact sub_eq_zero.mpr this

/-- Whether `formB` for `(L, repQ)` is tracked in `linForms` and checked by `badG3`:
always at depth 1 (`pk1 ∈ L`), and under chain honesty when all active nonce-slot
ratios of `repQ` are already matched in `(tnonInts, tnons)`. -/
def trackFormB (qS : ℕ) (pk1 : E) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (L : List E) (repQ : AlgRep (ZMod n)) : Bool :=
  decide (pk1 ∈ L) ||
    (hasHonestKey pk1 taggs L && allRatiosMatched qS tnonInts tnons repQ)

theorem trackFormB_of_mem {qS : ℕ} {pk1 : E} {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)} {tnons : List (TnonEntry n E M)}
    {L : List E} {repQ : AlgRep (ZMod n)} (h : pk1 ∈ L) :
    trackFormB qS pk1 taggs tnonInts tnons L repQ = true := by
  simp [trackFormB, h]

theorem trackFormB_of_hasHonestKey {qS : ℕ} {pk1 : E} {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)} {tnons : List (TnonEntry n E M)}
    {L : List E} {repQ : AlgRep (ZMod n)}
    (h : hasHonestKey pk1 taggs L = true)
    (hall : allRatiosMatched qS tnonInts tnons repQ = true) :
    trackFormB qS pk1 taggs tnonInts tnons L repQ = true := by
  simp [trackFormB, h, hall]

theorem trackFormB_cons_tagg_of_not_mem {qS : ℕ} {pk1 : E} {tgNew : TaggEntry n E}
    {taggs : List (TaggEntry n E)} {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {L : List E} {repQ : AlgRep (ZMod n)}
    (hnot : tgNew.Q ≠ 0 → tgNew.Q ∉ L) :
    trackFormB qS pk1 (tgNew :: taggs) tnonInts tnons L repQ =
      trackFormB qS pk1 taggs tnonInts tnons L repQ := by
  simp [trackFormB, hasHonestKey_cons_of_not_mem hnot]

/-- Whether `rep` hits a session-nonce product ratio `b₀ b₁` from recorded tables. -/
def anySessionBProdRatio (qS : ℕ) (tnonInts : List (TnonIntEntry n E))
    (tnons : List (TnonEntry n E M)) (rep : AlgRep (ZMod n)) : Bool :=
  (List.range qS).any fun j =>
    decide (rep.coeff (1 + 2 * j) ≠ 0 ∧
      tnons.any fun tn =>
        tnonInts.any fun ti =>
          rep.coeff (2 + 2 * j) - tn.b * ti.b * rep.coeff (1 + 2 * j) = 0)

theorem anySessionBProdRatio_eq_false {qS : ℕ} {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} {rep : AlgRep (ZMod n)}
    (h : anySessionBProdRatio qS tnonInts tnons rep = false) :
    ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 → ∀ tn ∈ tnons, ∀ ti ∈ tnonInts,
      rep.coeff (2 + 2 * j) - tn.b * ti.b * rep.coeff (1 + 2 * j) ≠ 0 := by
  intro j hj hc1 tn htn ti hti heq
  unfold anySessionBProdRatio at h
  have hany : (List.range qS).any (fun k =>
      decide (rep.coeff (1 + 2 * k) ≠ 0 ∧
        tnons.any fun tn' =>
          tnonInts.any fun ti' =>
            rep.coeff (2 + 2 * k) - tn'.b * ti'.b * rep.coeff (1 + 2 * k) = 0)) = true :=
    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
      decide_eq_true ⟨hc1, List.any_eq_true.mpr ⟨tn, htn,
        List.any_eq_true.mpr ⟨ti, hti, decide_eq_true heq⟩⟩⟩⟩
  cases hany.symm.trans h

end Helpers

/-! ## Passive bad-event checks -/

section Checks

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Passive bad-event check on initializing key list `L` in `Tagg`
(`G1` x-collision + `G3` already-resolved `formB = 0`). -/
def checkTagg (qS : ℕ) (pk1 : E) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (tsigs : List (TsigEntry n E X M)) (hsig : List (HsigDom X M × ZMod n))
    (L : List E) (Qpt : E) (repQ : AlgRep (ZMod n)) (formB : LinForm (HsigDom X M) n) : Bool :=
  let badG1 := decide (Qpt ≠ 0) &&
    (taggs.any (fun tg => decide (tg.Q ≠ 0 ∧ C.x Qpt = C.x tg.Q)) ||
      tnonInts.any (fun tn => decide (C.x Qpt = C.x tn.Q)) ||
      tnons.any (fun tn => decide (C.x Qpt = C.x tn.Q)) ||
      tsigs.any (fun ts => decide (C.x Qpt = C.x ts.Q)) ||
      decide (Qpt ∈ L) ||
      taggs.any (fun tg => decide (Qpt ∈ tg.L)))
  let badG3 := trackFormB qS pk1 taggs tnonInts tnons L repQ && formB.isResolved hsig &&
    decide (formB.eval hsig = 0)
  badG1 || badG3

/-- Passive bad-event check on fresh intermediate `b` in `TnonInt`
(`G4` output/sublist-product collision + `G5` session-nonce ratio collisions). -/
def checkTnonInt (qS : ℕ) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (tsigs : List (TsigEntry n E X M)) (b : ZMod n) : Bool :=
  let badG4 :=
    decide (b = 0) ||
      tnonInts.sublists.any (fun S1 => tnonInts.sublists.any fun S2 =>
        decide (b * sublistProd S1 = sublistProd S2)) ||
      tnons.any (fun tn1 => tnonInts.sublists.any fun S1 =>
        tnons.any fun tn2 => tnonInts.sublists.any fun S2 =>
          decide (tn1.b * (b * sublistProd S1) = tn2.b * sublistProd S2))
  let badG5Q :=
    taggs.any fun tg =>
      (List.range qS).any fun j =>
        decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
          tnons.any fun tn =>
            tnonInts.sublists.any fun S =>
              decide (tg.repQ.coeff (2 + 2 * j) -
                (tn.b * (b * sublistProd S)) * tg.repQ.coeff (1 + 2 * j) = 0))
  let badG5R :=
    tsigs.any fun ts =>
      (List.range qS).any fun j =>
        decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
          tnons.any fun tn =>
            tnonInts.sublists.any fun S =>
              decide (ts.repR.coeff (2 + 2 * j) -
                (tn.b * (b * sublistProd S)) * ts.repR.coeff (1 + 2 * j) = 0))
  let badG5F :=
    tsigs.any fun ts =>
      taggs.any fun tg =>
        [false, true].any fun evenR =>
          [false, true].any fun evenQ =>
            let rf := forgeRep ts.repR tg.repQ evenR ts.e (signCoeff evenQ)
            (List.range qS).any fun j =>
              decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
                tnons.any fun tn =>
                  tnonInts.sublists.any fun S =>
                    decide (rf.coeff (2 + 2 * j) -
                      (tn.b * (b * sublistProd S)) * rf.coeff (1 + 2 * j) = 0))
  badG4 || badG5Q || badG5R || badG5F

/-- Passive bad-event check on fresh root `b` in `Tnon`
(`G4` output/sublist-product collision + `G5` session-nonce ratio collisions). -/
def checkTnon (qS : ℕ) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (tsigs : List (TsigEntry n E X M)) (b : ZMod n) : Bool :=
  let badG4 :=
    decide (b = 0) ||
      tnonInts.sublists.any (fun S1 => tnons.any fun tn2 => tnonInts.sublists.any fun S2 =>
        decide (b * sublistProd S1 = tn2.b * sublistProd S2))
  let badG5Q :=
    taggs.any fun tg =>
      (List.range qS).any fun j =>
        decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧
          tnonInts.sublists.any fun S =>
            decide (tg.repQ.coeff (2 + 2 * j) -
              (b * sublistProd S) * tg.repQ.coeff (1 + 2 * j) = 0))
  let badG5R :=
    tsigs.any fun ts =>
      (List.range qS).any fun j =>
        decide (ts.repR.coeff (1 + 2 * j) ≠ 0 ∧
          tnonInts.sublists.any fun S =>
            decide (ts.repR.coeff (2 + 2 * j) -
              (b * sublistProd S) * ts.repR.coeff (1 + 2 * j) = 0))
  let badG5F :=
    tsigs.any fun ts =>
      match matchedTaggOf C taggs ts.Q with
      | none => false
      | some tg =>
        let rf := tsigRepF C ts tg
        (List.range qS).any fun j =>
          decide (rf.coeff (1 + 2 * j) ≠ 0 ∧
            tnonInts.sublists.any fun S =>
              decide (rf.coeff (2 + 2 * j) -
                (b * sublistProd S) * rf.coeff (1 + 2 * j) = 0))
  badG4 || badG5Q || badG5R || badG5F

/-- Passive bad-event check on fresh `(dom, e)` in `Tsig`. -/
def checkTsig (qS : ℕ) (pk1 : E) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E))
    (tnons : List (TnonEntry n E M)) (hsig : List (HsigDom X M × ZMod n))
    (linForms : List (LinForm (HsigDom X M) n))
    (dom : HsigDom X M) (R : E) (repR : AlgRep (ZMod n))
    (matchedTagg : Option (TaggEntry n E))
    (formA : LinForm (HsigDom X M) n) (formB : LinForm (HsigDom X M) n)
    (e : ZMod n) : Bool :=
  let badForms := linForms.any (fun F => F.justResolvedZero hsig dom e)
  match matchedTagg with
  | none => badForms
  | some tg =>
    let eps := signCoeff (n := n) (C.hasEvenY R)
    let gQ := signCoeff (n := n) (C.hasEvenY tg.Q)
    let rf := forgeRep repR tg.repQ (C.hasEvenY R) e gQ
    let allTnonsB :=
      tnons.flatMap fun tn => tnonInts.sublists.map fun S => tn.b * sublistProd S
    let badG6a := allTnonsB.any (fun b =>
      (List.range qS).any (fun j =>
        let uQ := tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j)
        decide (uQ ≠ 0 ∧
          rf.coeff (2 + 2 * j) - b * rf.coeff (1 + 2 * j) = 0)))
    let badG6b := (List.range qS).any (fun j =>
      decide (tg.repQ.coeff (1 + 2 * j) ≠ 0 ∧ rf.coeff (1 + 2 * j) = 0))
    let badG6d :=
      if !(trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ && decide (dom ∉ formA.keys) &&
          decide (dom ∉ formB.keys)) then
        false
      else
        let formD := LinForm.scaleAdd eps formA (e * gQ) formB
        if formB.isResolved hsig then
          formA.isResolved hsig && decide (formD.eval hsig = 0)
        else
          match formB.terms.find? (fun p => !inTbl hsig p.1) with
          | none => false
          | some (d1, wB1) =>
            decide (eps * formA.coeffOf d1 + (e * gQ) * wB1 = 0)
    badForms || badG6a || badG6b || badG6d

/-- Optional `formD` registered into `linForms` on a fresh `Tsig` draw. -/
def newTsigForms (qS : ℕ) (pk1 : E) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (dom : HsigDom X M) (R : E)
    (matchedTagg : Option (TaggEntry n E))
    (formA formB : LinForm (HsigDom X M) n) (e : ZMod n) :
    List (LinForm (HsigDom X M) n) :=
  match matchedTagg with
  | none => []
  | some tg =>
    if trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ && decide (dom ∉ formA.keys) &&
        decide (dom ∉ formB.keys) then
      [LinForm.scaleAdd (signCoeff (C.hasEvenY R)) formA
        (e * signCoeff (C.hasEvenY tg.Q)) formB]
    else
      []

end Checks

/-! ## Timestampless guard invariant -/

section GuardInv

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Timestampless relational invariant maintained whenever `bad = false`.
Nested `TaggEntry` / `TsigEntry` do not cache `formB` / `formA`; those are recovered
by `buildLinForm`. Intermediate nonce hashes live in `tnonInts`. -/
structure GuardInv (qS : ℕ) (pk1 : E)
    (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E))
    (tnons : List (TnonEntry n E M))
    (tsigs : List (TsigEntry n E X M))
    (hsig : List (HsigDom X M × ZMod n))
    (linForms : List (LinForm (HsigDom X M) n))
    (tprods : List (TprodEntry n))
    (slots : List (Option (SessionEq n)))
    (signed : List (List (List E) × M)) : Prop where
  hsig_nodup : (hsig.map Prod.fst).Nodup
  tsig_in_hsig : ∀ ts ∈ tsigs,
    inTbl hsig ts.dom = true ∧ lookupTbl hsig ts.dom = ts.e
  linForms_ok : ∀ F ∈ linForms,
    F.Wf ∧ (F.isResolved hsig = true → F.eval hsig ≠ 0)
  tagg_nodup : (taggs.map (·.L)).Nodup
  tagg_x_inj : ∀ tg1 ∈ taggs, ∀ tg2 ∈ taggs,
    tg1.Q ≠ 0 → tg2.Q ≠ 0 → C.x tg1.Q = C.x tg2.Q → tg1 = tg2
  tagg_dag : taggs.Pairwise (fun tgNew tgOld => tgNew.Q ≠ 0 → tgNew.Q ∉ tgOld.L)
  tagg_no_self : ∀ tg ∈ taggs, tg.Q ≠ 0 → tg.Q ∉ tg.L
  tagg_props : ∀ tg ∈ taggs,
    tg.repQ.betas.length = 2 * qS + 1 ∧
      (trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ = true →
        buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ ∈ linForms)
  tnon_b_ne_zero : ∀ tn ∈ tnons, tn.b ≠ 0
  tnonInt_b_ne_zero : ∀ ti ∈ tnonInts, ti.b ≠ 0
  tnonInt_sublists_prod_inj : ∀ S1 ∈ tnonInts.sublists, ∀ S2 ∈ tnonInts.sublists,
    sublistProd S1 = sublistProd S2 → S1 = S2
  tnon_sublists_prod_inj : ∀ tn1 ∈ tnons, ∀ S1 ∈ tnonInts.sublists,
    ∀ tn2 ∈ tnons, ∀ S2 ∈ tnonInts.sublists,
      tn1.b * sublistProd S1 = tn2.b * sublistProd S2 → tn1 = tn2 ∧ S1 = S2
  tsig_props : ∀ ts ∈ tsigs,
    ts.repR.betas.length = 2 * qS + 1 ∧
      (∀ tg, matchedTaggOf C taggs ts.Q = some tg →
        (∀ j < qS, tg.repQ.coeff (1 + 2 * j) ≠ 0 →
          (tsigRepF C ts tg).coeff (1 + 2 * j) ≠ 0) ∧
        (∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists, ∀ j < qS,
          (tsigRepF C ts tg).coeff (1 + 2 * j) ≠ 0 →
          (tsigRepF C ts tg).coeff (2 + 2 * j) -
              (tn.b * sublistProd S) * (tsigRepF C ts tg).coeff (1 + 2 * j) = 0 →
            ts.repR.coeff (2 + 2 * j) - (tn.b * sublistProd S) * ts.repR.coeff (1 + 2 * j) = 0 ∧
              tg.repQ.coeff (2 + 2 * j) -
                (tn.b * sublistProd S) * tg.repQ.coeff (1 + 2 * j) = 0) ∧
        (trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ = true →
          ts.dom ∉ (buildLinForm C pk1 qS taggs tnonInts tnons ts.repR).keys →
          ts.dom ∉ (buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ).keys →
          LinForm.scaleAdd (signCoeff (C.hasEvenY ts.R))
            (buildLinForm C pk1 qS taggs tnonInts tnons ts.repR)
            (ts.e * signCoeff (C.hasEvenY tg.Q))
            (buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ) ∈ linForms))
  slots_ok : ∀ j < qS, ∀ eq, (slots[j]?).getD none = some eq →
    ∃ tg ∈ taggs, ∃ tn ∈ tnons, ∃ tree tgs,
      (tree, tn.m) ∈ signed ∧ tree.head? = some tg.L ∧
        NestedTaggs pk1 taggs tree tgs ∧
        tg.Q ≠ 0 ∧ C.x tg.Q = C.x tn.Q ∧
        ⟨eq.b⟩ ∈ tprods ∧
        (∃ tis : List (TnonIntEntry n E),
          tis.length = tree.length - 1 ∧
          (∀ ti ∈ tis, ti ∈ tnonInts) ∧
          eq.b = tn.b * (tis.map (·.b)).prod ∧
          (∀ d < tis.length, ∃ ti tg',
            tis[d]? = some ti ∧ tgs[d + 1]? = some tg' ∧ tg'.Q ≠ 0 ∧ C.x ti.Q = C.x tg'.Q)) ∧
        eq.a = nestedAProd pk1 tgs ∧
        eq.g = signCoeff (C.hasEvenY tg.Q) ∧
        eq.gacc = 1 ∧
        eq.evenR = C.hasEvenY (tn.effR C) ∧
          inTbl hsig (C.x (tn.effR C), C.x tg.Q, tn.m) = true ∧
          lookupTbl hsig (C.x (tn.effR C), C.x tg.Q, tn.m) = eq.e

/-- `GuardInv` holds on the initial empty reduction state. -/
theorem guardInv_empty (qS : ℕ) (pk1 : E) :
    GuardInv C qS pk1
      ([] : List (TaggEntry n E))
      ([] : List (TnonIntEntry n E))
      ([] : List (TnonEntry n E M))
      ([] : List (TsigEntry n E X M))
      ([] : List (HsigDom X M × ZMod n))
      ([] : List (LinForm (HsigDom X M) n))
      ([] : List (TprodEntry n))
      (List.replicate qS (none : Option (SessionEq n)))
      ([] : List (List (List E) × M)) where
  hsig_nodup := List.nodup_nil
  tsig_in_hsig := by intro _ h; cases h
  linForms_ok := by intro _ h; cases h
  tagg_nodup := List.nodup_nil
  tagg_x_inj := by intro _ h; cases h
  tagg_dag := List.Pairwise.nil
  tagg_no_self := by intro _ h; cases h
  tagg_props := by intro _ h; cases h
  tnon_b_ne_zero := by intro _ h; cases h
  tnonInt_b_ne_zero := by intro _ h; cases h
  tnonInt_sublists_prod_inj := by
    intro S1 hS1 S2 hS2 _
    simp at hS1 hS2
    rw [hS1, hS2]
  tnon_sublists_prod_inj := by intro _ h; cases h
  tsig_props := by intro _ h; cases h
  slots_ok := by
    intro j hj eq hs
    rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_replicate] at hs
    cases hs

theorem buildLinForm_wf (pk1 : E) (qS : ℕ) (taggs : List (TaggEntry n E))
    (tnonInts : List (TnonIntEntry n E)) (tnons : List (TnonEntry n E M))
    (rep : AlgRep (ZMod n)) :
    (buildLinForm C pk1 qS taggs tnonInts tnons rep).Wf :=
  LinForm.mkCanon_wf _ _

/-- Prepending a new `tgNew` whose `Q` does not x-collide with any `tn ∈ tnons`
or `ti ∈ tnonInts` leaves `buildLinForm` unchanged for every `rep`. -/
theorem buildLinForm_cons_tagg {qS : ℕ} {pk1 : E} {tgNew : TaggEntry n E}
    {taggs : List (TaggEntry n E)} {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} (rep : AlgRep (ZMod n))
    (hnoCol : tgNew.Q ≠ 0 → ∀ tn ∈ tnons, C.x tgNew.Q ≠ C.x tn.Q)
    (hnoColInt : tgNew.Q ≠ 0 → ∀ ti ∈ tnonInts, C.x tgNew.Q ≠ C.x ti.Q) :
    buildLinForm C pk1 qS (tgNew :: taggs) tnonInts tnons rep =
      buildLinForm C pk1 qS taggs tnonInts tnons rep := by
  unfold buildLinForm rawLinTerms
  congr 1
  apply List.filterMap_congr
  intro j _
  unfold rawLinStep
  by_cases hc1 : rep.coeff (1 + 2 * j) = 0
  · simp [hc1]
  · simp only [hc1, ↓reduceIte]
    cases hslot : findLinBSlot tnonInts tnons (rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j)) with
    | none => rfl
    | some slot =>
      rcases slot with ⟨tn, S⟩
      have hmtg : matchedTaggOf C (tgNew :: taggs) tn.Q = matchedTaggOf C taggs tn.Q := by
        unfold matchedTaggOf
        have htnMem := findLinBSlot_some_mem_tnon hslot
        have hfalse : decide (tgNew.Q ≠ 0 ∧ C.x tgNew.Q = C.x tn.Q) = false := by
          rw [decide_eq_false_iff_not]
          rintro ⟨hq0, hxeq⟩
          exact hnoCol hq0 tn htnMem hxeq
        rw [List.find?_cons, hfalse]
      have hw : rawLinHonestWeight C pk1 (tgNew :: taggs) tn S =
          rawLinHonestWeight C pk1 taggs tn S := by
        unfold rawLinHonestWeight
        rw [hmtg]
        have hSsub := List.mem_sublists.mp (findLinBSlot_some_mem_sublists hslot)
        have hnoNew : S.any (fun ti => decide (tgNew.Q ≠ 0 ∧ C.x tgNew.Q = C.x ti.Q)) = false := by
          rw [List.any_eq_false]
          intro ti hti
          simp only [decide_eq_true_eq]
          rintro ⟨hq0, hxeq⟩
          exact hnoColInt hq0 ti (hSsub.subset hti) hxeq
        cases matchedTaggOf C taggs tn.Q with
        | none => rfl
        | some tg0 => simp only [List.filter_cons, hnoNew, Bool.false_eq_true, ↓reduceIte]
      simp [hw, hmtg]

/-- Construct a fresh `TaggEntry` (matches `ensureKeyList` record shape). -/
def mkTaggEntry (L : List E) (Qpt : E) (coefs : List (ZMod n))
    (keyReps : List (AlgRep (ZMod n))) (repQ : AlgRep (ZMod n)) :
    TaggEntry n E :=
  ⟨L, Qpt, coefs, keyReps, repQ⟩

/-- Preservation of `GuardInv` on initializing a fresh key list `L` when
`checkTagg = false`. -/
theorem guardInv_step_tagg {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {L : List E} {Qpt : E} {coefs : List (ZMod n)}
    {keyReps : List (AlgRep (ZMod n))} {repQ : AlgRep (ZMod n)}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (hLfresh : L ∉ taggs.map (·.L))
    (hrepLen : repQ.betas.length = 2 * qS + 1)
    (hnoBad : checkTagg C qS pk1 taggs tnonInts tnons tsigs hsig L Qpt repQ
      (buildLinForm C pk1 qS taggs tnonInts tnons repQ) = false) :
    GuardInv C qS pk1
      (mkTaggEntry L Qpt coefs keyReps repQ :: taggs) tnonInts tnons tsigs hsig
      (if trackFormB qS pk1 taggs tnonInts tnons L repQ then
        buildLinForm C pk1 qS taggs tnonInts tnons repQ :: linForms else linForms)
      tprods slots signed := by
  set formB := buildLinForm C pk1 qS taggs tnonInts tnons repQ
  set tgNew := mkTaggEntry L Qpt coefs keyReps repQ
  set linForms' := if trackFormB qS pk1 taggs tnonInts tnons L repQ then formB :: linForms else linForms
  unfold checkTagg at hnoBad
  simp only [Bool.or_eq_false_iff] at hnoBad
  obtain ⟨hnoG1, hnoG3⟩ := hnoBad
  simp only [Bool.and_eq_false_imp, Bool.or_eq_false_iff,
    decide_eq_true_eq, List.any_eq_false] at hnoG1
  have hnoColTagg : Qpt ≠ 0 → ∀ tg ∈ taggs, tg.Q ≠ 0 → C.x Qpt ≠ C.x tg.Q := by
    intro hq0 tg htg htg0 heq
    exact (hnoG1 hq0).1.1.1.1.1 tg htg ⟨htg0, heq⟩
  have hnoColTnonInt : Qpt ≠ 0 → ∀ ti ∈ tnonInts, C.x Qpt ≠ C.x ti.Q := by
    intro hq0 ti hti heq
    exact (hnoG1 hq0).1.1.1.1.2 ti hti heq
  have hnoColTnon : Qpt ≠ 0 → ∀ tn ∈ tnons, C.x Qpt ≠ C.x tn.Q := by
    intro hq0 tn htn heq
    exact (hnoG1 hq0).1.1.1.2 tn htn heq
  have hnoColTsig : Qpt ≠ 0 → ∀ ts ∈ tsigs, C.x Qpt ≠ C.x ts.Q := by
    intro hq0 ts hts heq
    exact (hnoG1 hq0).1.1.2 ts hts heq
  have hnotInL : Qpt ≠ 0 → Qpt ∉ L := by
    intro hq0 hmem
    exact decide_eq_false_iff_not.mp (hnoG1 hq0).1.2 hmem
  have hnotInTaggL : Qpt ≠ 0 → ∀ tg ∈ taggs, Qpt ∉ tg.L := by
    intro hq0 tg htg hmem
    exact (hnoG1 hq0).2 tg htg hmem
  have hsubLf : ∀ F ∈ linForms, F ∈ linForms' := by
    intro F hF
    by_cases hp : trackFormB qS pk1 taggs tnonInts tnons L repQ = true <;> simp [linForms', hp, hF]
  refine
    { hsig_nodup := hinv.hsig_nodup
      tsig_in_hsig := hinv.tsig_in_hsig
      linForms_ok := ?_
      tagg_nodup := by
        rw [List.map_cons, List.nodup_cons]
        exact ⟨hLfresh, hinv.tagg_nodup⟩
      tagg_x_inj := ?_
      tagg_dag := by
        rw [List.pairwise_cons]
        exact ⟨fun tg htg hq0 => hnotInTaggL hq0 tg htg, hinv.tagg_dag⟩
      tagg_no_self := by
        intro tg htg hq0
        rcases List.mem_cons.mp htg with rfl | hOld
        · exact hnotInL hq0
        · exact hinv.tagg_no_self tg hOld hq0
      tagg_props := ?_
      tnon_b_ne_zero := hinv.tnon_b_ne_zero
      tnonInt_b_ne_zero := hinv.tnonInt_b_ne_zero
      tnonInt_sublists_prod_inj := hinv.tnonInt_sublists_prod_inj
      tnon_sublists_prod_inj := hinv.tnon_sublists_prod_inj
      tsig_props := ?_
      slots_ok := ?_ }
  · intro F hF
    by_cases hp : trackFormB qS pk1 taggs tnonInts tnons L repQ = true
    · simp only [linForms', hp, ↓reduceIte, List.mem_cons] at hF
      rcases hF with rfl | hOld
      · refine ⟨buildLinForm_wf C pk1 qS taggs tnonInts tnons repQ, ?_⟩
        intro hres
        change (trackFormB qS pk1 taggs tnonInts tnons L repQ && formB.isResolved hsig &&
          decide (formB.eval hsig = 0)) = false at hnoG3
        simp only [hp, hres, Bool.true_and, decide_eq_false_iff_not] at hnoG3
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
    · refine ⟨hrepLen, ?_⟩
      intro hp
      rw [trackFormB_cons_tagg_of_not_mem (by simpa [tgNew, mkTaggEntry] using hnotInL)] at hp
      have hEq : buildLinForm C pk1 qS (tgNew :: taggs) tnonInts tnons tgNew.repQ = formB := by
        change buildLinForm C pk1 qS (tgNew :: taggs) tnonInts tnons repQ = formB
        exact buildLinForm_cons_tagg C (qS := qS) (pk1 := pk1) (taggs := taggs)
          (tnonInts := tnonInts) (tgNew := tgNew) repQ hnoColTnon hnoColTnonInt
      rw [hEq]
      change trackFormB qS pk1 taggs tnonInts tnons L repQ = true at hp
      simp [linForms', hp]
    · obtain ⟨hlen, hmem⟩ := hinv.tagg_props tg hOld
      refine ⟨hlen, fun hp => ?_⟩
      rw [trackFormB_cons_tagg_of_not_mem (fun hq0 => hnotInTaggL hq0 tg hOld)] at hp
      have hEq := buildLinForm_cons_tagg C (qS := qS) (pk1 := pk1) (taggs := taggs)
        (tnonInts := tnonInts) (tgNew := tgNew) tg.repQ hnoColTnon hnoColTnonInt
      rw [hEq]
      exact hsubLf _ (hmem hp)
  · intro ts hts
    obtain ⟨hlen, hrest⟩ := hinv.tsig_props ts hts
    have hfind : matchedTaggOf C (tgNew :: taggs) ts.Q =
        matchedTaggOf C taggs ts.Q := by
      unfold matchedTaggOf
      have hf : decide (tgNew.Q ≠ 0 ∧ C.x tgNew.Q = C.x ts.Q) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨hq0, hxeq⟩
        exact hnoColTsig hq0 ts hts hxeq
      rw [List.find?_cons, hf]
    refine ⟨hlen, ?_⟩
    intro tg htg
    have htgOld : matchedTaggOf C taggs ts.Q = some tg := by
      rw [← hfind]; exact htg
    have htgMem : tg ∈ taggs := by
      simpa [matchedTaggOf] using List.mem_of_find?_eq_some htgOld
    obtain ⟨hc1, hrat, hsc⟩ := hrest tg htgOld
    refine ⟨hc1, hrat, ?_⟩
    have hEqA := buildLinForm_cons_tagg C (qS := qS) (pk1 := pk1) (taggs := taggs)
      (tnonInts := tnonInts) (tgNew := tgNew) ts.repR hnoColTnon hnoColTnonInt
    have hEqB := buildLinForm_cons_tagg C (qS := qS) (pk1 := pk1) (taggs := taggs)
      (tnonInts := tnonInts) (tgNew := tgNew) tg.repQ hnoColTnon hnoColTnonInt
    intro hp hA hB
    rw [trackFormB_cons_tagg_of_not_mem (fun hq0 => hnotInTaggL hq0 tg htgMem)] at hp
    rw [hEqA] at hA ⊢
    rw [hEqB] at hB ⊢
    exact hsubLf _ (hsc hp hA hB)
  · intro j hj eq hs
    obtain ⟨tg, htg, tn, htn, tree, tgs, hsigned, hhead, hnested, rest⟩ :=
      hinv.slots_ok j hj eq hs
    exact ⟨tg, List.mem_cons_of_mem _ htg, tn, htn, tree, tgs, hsigned, hhead,
      hnested.mono (fun _ h => List.mem_cons_of_mem _ h), rest⟩

/-- Prepending a new `tnNew` whose `b * sublistProd S` avoids `rep`'s ratios leaves
`buildLinForm` unchanged. -/
theorem buildLinForm_cons_tnon {qS : ℕ} {pk1 : E} {tnNew : TnonEntry n E M}
    {taggs : List (TaggEntry n E)} {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} (rep : AlgRep (ZMod n))
    (hnoProd : ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 →
      ∀ S ∈ tnonInts.sublists,
        rep.coeff (2 + 2 * j) - (tnNew.b * sublistProd S) * rep.coeff (1 + 2 * j) ≠ 0) :
    buildLinForm C pk1 qS taggs tnonInts (tnNew :: tnons) rep =
      buildLinForm C pk1 qS taggs tnonInts tnons rep := by
  unfold buildLinForm rawLinTerms
  congr 1
  apply List.filterMap_congr
  intro j hj
  have hjlt : j < qS := List.mem_range.mp hj
  unfold rawLinStep
  by_cases hc1 : rep.coeff (1 + 2 * j) = 0
  · simp [hc1]
  · simp only [hc1, ↓reduceIte]
    set bCand := rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j)
    have hprodNe : ∀ S ∈ tnonInts.sublists, tnNew.b * sublistProd S ≠ bCand := by
      intro S hS h
      apply hnoProd j hjlt hc1 S hS
      rw [h, div_mul_cancel₀ _ hc1, sub_self]
    rw [findLinBSlot_cons_tnon hprodNe]

/-- Prepending a new intermediate `tiNew` that avoids product ratios leaves
`buildLinForm` unchanged. -/
theorem buildLinForm_cons_tnonInt {qS : ℕ} {pk1 : E} {tiNew : TnonIntEntry n E}
    {taggs : List (TaggEntry n E)} {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)} (rep : AlgRep (ZMod n))
    (hnoProd : ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 →
      ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists,
        rep.coeff (2 + 2 * j) - (tn.b * (tiNew.b * sublistProd S)) * rep.coeff (1 + 2 * j) ≠ 0) :
    buildLinForm C pk1 qS taggs (tiNew :: tnonInts) tnons rep =
      buildLinForm C pk1 qS taggs tnonInts tnons rep := by
  unfold buildLinForm rawLinTerms
  congr 1
  apply List.filterMap_congr
  intro j hj
  have hjlt : j < qS := List.mem_range.mp hj
  unfold rawLinStep
  by_cases hc1 : rep.coeff (1 + 2 * j) = 0
  · simp [hc1]
  · simp only [hc1, ↓reduceIte]
    set bCand := rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j)
    have hblock : ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists,
        tn.b * (tiNew.b * sublistProd S) ≠ bCand := by
      intro tn htn S hS heq
      apply hnoProd j hjlt hc1 tn htn S hS
      rwa [heq, div_mul_cancel₀ _ hc1, sub_self]
    rw [findLinBSlot_cons_tnonInt (tnonInts := tnonInts) hblock]

/-- Preservation of `GuardInv` on a fresh root `Tnon` draw when `checkTnon = false`. -/
theorem guardInv_step_tnon {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {tnNew : TnonEntry n E M}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (hnoBad : checkTnon C qS taggs tnonInts tnons tsigs tnNew.b = false) :
    GuardInv C qS pk1 taggs tnonInts (tnNew :: tnons) tsigs hsig linForms
      tprods slots signed := by
  unfold checkTnon at hnoBad
  repeat rw [Bool.or_eq_false_iff] at hnoBad
  rcases hnoBad with ⟨⟨⟨⟨hnoG4Zero, hnoG4Prod⟩, hnoG5Q⟩, hnoG5R⟩, hnoG5F⟩
  have hbNeZero : tnNew.b ≠ 0 := by
    intro h0
    simp [h0] at hnoG4Zero
  have hbNeProd : ∀ S1 ∈ tnonInts.sublists, ∀ tn2 ∈ tnons, ∀ S2 ∈ tnonInts.sublists,
      tnNew.b * sublistProd S1 ≠ tn2.b * sublistProd S2 := by
    intro S1 hS1 tn2 htn2 S2 hS2 heq
    have h1 : tnonInts.sublists.any (fun S1 => tnons.any fun tn2 => tnonInts.sublists.any fun S2 =>
        decide (tnNew.b * sublistProd S1 = tn2.b * sublistProd S2)) = true :=
      List.any_eq_true.mpr ⟨S1, hS1, List.any_eq_true.mpr ⟨tn2, htn2,
        List.any_eq_true.mpr ⟨S2, hS2, decide_eq_true heq⟩⟩⟩
    rw [h1] at hnoG4Prod
    cases hnoG4Prod
  have hnoQ : ∀ tg ∈ taggs, ∀ j < qS, tg.repQ.coeff (1 + 2 * j) ≠ 0 →
      ∀ S ∈ tnonInts.sublists,
        tg.repQ.coeff (2 + 2 * j) - (tnNew.b * sublistProd S) * tg.repQ.coeff (1 + 2 * j) ≠ 0 := by
    intro tg htg j hj hc1 S hS heq
    have h1 : taggs.any (fun t => (List.range qS).any (fun k =>
        decide (t.repQ.coeff (1 + 2 * k) ≠ 0 ∧
          tnonInts.sublists.any (fun S' =>
            decide (t.repQ.coeff (2 + 2 * k) -
              (tnNew.b * sublistProd S') * t.repQ.coeff (1 + 2 * k) = 0))))) = true :=
      List.any_eq_true.mpr ⟨tg, htg, List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
        decide_eq_true ⟨hc1, List.any_eq_true.mpr ⟨S, hS, decide_eq_true heq⟩⟩⟩⟩
    rw [h1] at hnoG5Q
    cases hnoG5Q
  have hnoR : ∀ ts ∈ tsigs, ∀ j < qS, ts.repR.coeff (1 + 2 * j) ≠ 0 →
      ∀ S ∈ tnonInts.sublists,
        ts.repR.coeff (2 + 2 * j) - (tnNew.b * sublistProd S) * ts.repR.coeff (1 + 2 * j) ≠ 0 := by
    intro ts hts j hj hc1 S hS heq
    have h1 : tsigs.any (fun t => (List.range qS).any (fun k =>
        decide (t.repR.coeff (1 + 2 * k) ≠ 0 ∧
          tnonInts.sublists.any (fun S' =>
            decide (t.repR.coeff (2 + 2 * k) -
              (tnNew.b * sublistProd S') * t.repR.coeff (1 + 2 * k) = 0))))) = true :=
      List.any_eq_true.mpr ⟨ts, hts, List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
        decide_eq_true ⟨hc1, List.any_eq_true.mpr ⟨S, hS, decide_eq_true heq⟩⟩⟩⟩
    rw [h1] at hnoG5R
    cases hnoG5R
  refine
    { hsig_nodup := hinv.hsig_nodup
      tsig_in_hsig := hinv.tsig_in_hsig
      linForms_ok := hinv.linForms_ok
      tagg_nodup := hinv.tagg_nodup
      tagg_x_inj := hinv.tagg_x_inj
      tagg_dag := hinv.tagg_dag
      tagg_no_self := hinv.tagg_no_self
      tagg_props := ?_
      tnon_b_ne_zero := by
        intro tn htn
        rcases List.mem_cons.mp htn with rfl | htn'
        · exact hbNeZero
        · exact hinv.tnon_b_ne_zero tn htn'
      tnonInt_b_ne_zero := hinv.tnonInt_b_ne_zero
      tnonInt_sublists_prod_inj := hinv.tnonInt_sublists_prod_inj
      tnon_sublists_prod_inj := by
        intro tn1 htn1 S1 hS1 tn2 htn2 S2 hS2 heq
        rcases List.mem_cons.mp htn1 with rfl | htn1'
        · rcases List.mem_cons.mp htn2 with rfl | htn2'
          · exact ⟨rfl, hinv.tnonInt_sublists_prod_inj S1 hS1 S2 hS2
              (mul_left_cancel₀ hbNeZero heq)⟩
          · exact (hbNeProd S1 hS1 tn2 htn2' S2 hS2 heq).elim
        · rcases List.mem_cons.mp htn2 with rfl | htn2'
          · exact (hbNeProd S2 hS2 tn1 htn1' S1 hS1 heq.symm).elim
          · exact hinv.tnon_sublists_prod_inj tn1 htn1' S1 hS1 tn2 htn2' S2 hS2 heq
      tsig_props := ?_
      slots_ok := ?_ }
  · intro tg htg
    obtain ⟨hlen, hmem⟩ := hinv.tagg_props tg htg
    refine ⟨hlen, fun hp => ?_⟩
    have hEq := buildLinForm_cons_tnon C (qS := qS) (pk1 := pk1) (taggs := taggs)
      (tnonInts := tnonInts) (tnons := tnons) (tnNew := tnNew) tg.repQ (hnoQ tg htg)
    have htrackEq : trackFormB qS pk1 taggs tnonInts (tnNew :: tnons) tg.L tg.repQ =
        trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ := by
      unfold trackFormB
      rw [allRatiosMatched_cons_tnon (hnoQ tg htg)]
    rw [htrackEq] at hp
    rw [hEq]
    exact hmem hp
  · intro ts hts
    obtain ⟨hlen, hrest⟩ := hinv.tsig_props ts hts
    refine ⟨hlen, fun tg htg => ?_⟩
    obtain ⟨hc1, hrat, hsc⟩ := hrest tg htg
    have htgMem : tg ∈ taggs := by
      simpa [matchedTaggOf] using List.mem_of_find?_eq_some htg
    have hEqA := buildLinForm_cons_tnon C (qS := qS) (pk1 := pk1) (taggs := taggs)
      (tnonInts := tnonInts) (tnons := tnons) (tnNew := tnNew) ts.repR (hnoR ts hts)
    have hEqB := buildLinForm_cons_tnon C (qS := qS) (pk1 := pk1) (taggs := taggs)
      (tnonInts := tnonInts) (tnons := tnons) (tnNew := tnNew) tg.repQ (hnoQ tg htgMem)
    refine ⟨hc1, ?_, ?_⟩
    · intro tn htn S hS j hj hrf1 hrfEq
      rcases List.mem_cons.mp htn with rfl | htnOld
      · exfalso
        have h1 : tsigs.any (fun t =>
            match matchedTaggOf C taggs t.Q with
            | none => false
            | some tg' =>
              let rf := tsigRepF C t tg'
              (List.range qS).any (fun k =>
                decide (rf.coeff (1 + 2 * k) ≠ 0 ∧
                  tnonInts.sublists.any fun S' =>
                    decide (rf.coeff (2 + 2 * k) -
                      (tn.b * sublistProd S') * rf.coeff (1 + 2 * k) = 0)))) = true :=
          List.any_eq_true.mpr ⟨ts, hts, by
            rw [htg]
            exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true
              ⟨hrf1, List.any_eq_true.mpr ⟨S, hS, decide_eq_true hrfEq⟩⟩⟩⟩
        rw [h1] at hnoG5F
        cases hnoG5F
      · exact hrat tn htnOld S hS j hj hrf1 hrfEq
    · intro hp hA hB
      have htrackEq : trackFormB qS pk1 taggs tnonInts (tnNew :: tnons) tg.L tg.repQ =
          trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ := by
        unfold trackFormB
        rw [allRatiosMatched_cons_tnon (hnoQ tg htgMem)]
      rw [htrackEq] at hp
      rw [hEqA] at hA ⊢
      rw [hEqB] at hB ⊢
      exact hsc hp hA hB
  · intro j hj eq hs
    obtain ⟨tg, htg, tn, htn, tree, tgs, rest⟩ := hinv.slots_ok j hj eq hs
    exact ⟨tg, htg, tn, List.mem_cons_of_mem _ htn, tree, tgs, rest⟩

/-- Preservation of `GuardInv` on a fresh intermediate `TnonInt` draw when
`checkTnonInt = false`. Intermediate tables do not affect `buildLinForm`. -/
theorem guardInv_step_tnonInt {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {tiNew : TnonIntEntry n E}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (hnoBad : checkTnonInt qS taggs tnonInts tnons tsigs tiNew.b = false) :
    GuardInv C qS pk1 taggs (tiNew :: tnonInts) tnons tsigs hsig linForms
      tprods slots signed := by
  unfold checkTnonInt at hnoBad
  repeat rw [Bool.or_eq_false_iff] at hnoBad
  rcases hnoBad with ⟨⟨⟨⟨⟨hnoG4Zero, hnoG4Int⟩, hnoG4Prod⟩, hnoG5Q⟩, hnoG5R⟩, hnoG5F⟩
  have hbNeZero : tiNew.b ≠ 0 := by
    intro h0
    simp [h0] at hnoG4Zero
  have hbNeInt : ∀ S1 ∈ tnonInts.sublists, ∀ S2 ∈ tnonInts.sublists,
      tiNew.b * sublistProd S1 ≠ sublistProd S2 := by
    intro S1 hS1 S2 hS2 heq
    have h1 : tnonInts.sublists.any (fun S1 => tnonInts.sublists.any fun S2 =>
        decide (tiNew.b * sublistProd S1 = sublistProd S2)) = true :=
      List.any_eq_true.mpr ⟨S1, hS1, List.any_eq_true.mpr ⟨S2, hS2, decide_eq_true heq⟩⟩
    rw [h1] at hnoG4Int
    cases hnoG4Int
  have hbNeProd : ∀ tn1 ∈ tnons, ∀ S1 ∈ tnonInts.sublists,
      ∀ tn2 ∈ tnons, ∀ S2 ∈ tnonInts.sublists,
        tn1.b * (tiNew.b * sublistProd S1) ≠ tn2.b * sublistProd S2 := by
    intro tn1 htn1 S1 hS1 tn2 htn2 S2 hS2 heq
    have h1 : tnons.any (fun tn1 => tnonInts.sublists.any fun S1 =>
        tnons.any fun tn2 => tnonInts.sublists.any fun S2 =>
          decide (tn1.b * (tiNew.b * sublistProd S1) = tn2.b * sublistProd S2)) = true :=
      List.any_eq_true.mpr ⟨tn1, htn1, List.any_eq_true.mpr ⟨S1, hS1,
        List.any_eq_true.mpr ⟨tn2, htn2, List.any_eq_true.mpr ⟨S2, hS2, decide_eq_true heq⟩⟩⟩⟩
    rw [h1] at hnoG4Prod
    cases hnoG4Prod
  have hnoQ : ∀ tg ∈ taggs, ∀ j < qS, tg.repQ.coeff (1 + 2 * j) ≠ 0 →
      ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists,
        tg.repQ.coeff (2 + 2 * j) -
          (tn.b * (tiNew.b * sublistProd S)) * tg.repQ.coeff (1 + 2 * j) ≠ 0 := by
    intro tg htg j hj hc1 tn htn S hS heq
    have h1 : taggs.any (fun t => (List.range qS).any (fun k =>
        decide (t.repQ.coeff (1 + 2 * k) ≠ 0 ∧
          tnons.any fun tn' => tnonInts.sublists.any fun S' =>
            decide (t.repQ.coeff (2 + 2 * k) -
              (tn'.b * (tiNew.b * sublistProd S')) * t.repQ.coeff (1 + 2 * k) = 0)))) = true :=
      List.any_eq_true.mpr ⟨tg, htg, List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
        decide_eq_true ⟨hc1, List.any_eq_true.mpr ⟨tn, htn,
          List.any_eq_true.mpr ⟨S, hS, decide_eq_true heq⟩⟩⟩⟩⟩
    rw [h1] at hnoG5Q
    cases hnoG5Q
  have hnoR : ∀ ts ∈ tsigs, ∀ j < qS, ts.repR.coeff (1 + 2 * j) ≠ 0 →
      ∀ tn ∈ tnons, ∀ S ∈ tnonInts.sublists,
        ts.repR.coeff (2 + 2 * j) -
          (tn.b * (tiNew.b * sublistProd S)) * ts.repR.coeff (1 + 2 * j) ≠ 0 := by
    intro ts hts j hj hc1 tn htn S hS heq
    have h1 : tsigs.any (fun t => (List.range qS).any (fun k =>
        decide (t.repR.coeff (1 + 2 * k) ≠ 0 ∧
          tnons.any fun tn' => tnonInts.sublists.any fun S' =>
            decide (t.repR.coeff (2 + 2 * k) -
              (tn'.b * (tiNew.b * sublistProd S')) * t.repR.coeff (1 + 2 * k) = 0)))) = true :=
      List.any_eq_true.mpr ⟨ts, hts, List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
        decide_eq_true ⟨hc1, List.any_eq_true.mpr ⟨tn, htn,
          List.any_eq_true.mpr ⟨S, hS, decide_eq_true heq⟩⟩⟩⟩⟩
    rw [h1] at hnoG5R
    cases hnoG5R
  refine
    { hsig_nodup := hinv.hsig_nodup
      tsig_in_hsig := hinv.tsig_in_hsig
      linForms_ok := hinv.linForms_ok
      tagg_nodup := hinv.tagg_nodup
      tagg_x_inj := hinv.tagg_x_inj
      tagg_dag := hinv.tagg_dag
      tagg_no_self := hinv.tagg_no_self
      tagg_props := fun tg htg => by
        obtain ⟨hlen, hmem⟩ := hinv.tagg_props tg htg
        refine ⟨hlen, fun hp => ?_⟩
        have hEq := buildLinForm_cons_tnonInt C (qS := qS) (pk1 := pk1) (taggs := taggs)
          (tnonInts := tnonInts) (tiNew := tiNew) tg.repQ (hnoQ tg htg)
        have htrackEq : trackFormB qS pk1 taggs (tiNew :: tnonInts) tnons tg.L tg.repQ =
            trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ := by
          unfold trackFormB
          rw [allRatiosMatched_cons_tnonInt (hnoQ tg htg)]
        rw [htrackEq] at hp
        rw [hEq]
        exact hmem hp
      tnon_b_ne_zero := hinv.tnon_b_ne_zero
      tnonInt_b_ne_zero := by
        intro ti hti
        rcases List.mem_cons.mp hti with rfl | hti'
        · exact hbNeZero
        · exact hinv.tnonInt_b_ne_zero ti hti'
      tnonInt_sublists_prod_inj := by
        intro S1 hS1 S2 hS2 heq
        rw [List.mem_sublists] at hS1 hS2
        cases hS1 with
        | cons _ h1 =>
          cases hS2 with
          | cons _ h2 =>
            exact hinv.tnonInt_sublists_prod_inj _ (List.mem_sublists.mpr h1) _
              (List.mem_sublists.mpr h2) heq
          | cons_cons _ h2 =>
            exact (hbNeInt _ (List.mem_sublists.mpr h2) _ (List.mem_sublists.mpr h1) heq.symm).elim
        | cons_cons _ h1 =>
          cases hS2 with
          | cons _ h2 =>
            exact (hbNeInt _ (List.mem_sublists.mpr h1) _ (List.mem_sublists.mpr h2) heq).elim
          | cons_cons _ h2 =>
            exact congrArg (tiNew :: ·)
              (hinv.tnonInt_sublists_prod_inj _ (List.mem_sublists.mpr h1) _
                (List.mem_sublists.mpr h2) (mul_left_cancel₀ hbNeZero heq))
      tnon_sublists_prod_inj := by
        intro tn1 htn1 S1 hS1 tn2 htn2 S2 hS2 heq
        rw [List.mem_sublists] at hS1 hS2
        cases hS1 with
        | cons _ h1 =>
          cases hS2 with
          | cons _ h2 =>
            exact hinv.tnon_sublists_prod_inj tn1 htn1 _ (List.mem_sublists.mpr h1)
              tn2 htn2 _ (List.mem_sublists.mpr h2) heq
          | cons_cons _ h2 =>
            exact (hbNeProd tn2 htn2 _ (List.mem_sublists.mpr h2) tn1 htn1 _
              (List.mem_sublists.mpr h1) heq.symm).elim
        | cons_cons _ h1 =>
          cases hS2 with
          | cons _ h2 =>
            exact (hbNeProd tn1 htn1 _ (List.mem_sublists.mpr h1) tn2 htn2 _
              (List.mem_sublists.mpr h2) heq).elim
          | cons_cons _ h2 =>
            rename_i S1' S2'
            have heq' : tiNew.b * (tn1.b * sublistProd S1') = tiNew.b * (tn2.b * sublistProd S2') := by
              simpa [sublistProd_cons, mul_left_comm, mul_comm, mul_assoc] using heq
            have ⟨htn, hS⟩ := hinv.tnon_sublists_prod_inj tn1 htn1 S1' (List.mem_sublists.mpr h1)
              tn2 htn2 S2' (List.mem_sublists.mpr h2) (mul_left_cancel₀ hbNeZero heq')
            exact ⟨htn, congrArg (tiNew :: ·) hS⟩
      tsig_props := fun ts hts => by
        obtain ⟨hlen, hrest⟩ := hinv.tsig_props ts hts
        refine ⟨hlen, fun tg htg => ?_⟩
        obtain ⟨hc1, hrat, hsc⟩ := hrest tg htg
        have htgMem : tg ∈ taggs := by
          simpa [matchedTaggOf] using List.mem_of_find?_eq_some htg
        have hEqA := buildLinForm_cons_tnonInt C (qS := qS) (pk1 := pk1) (taggs := taggs)
          (tnonInts := tnonInts) (tnons := tnons) (tiNew := tiNew) ts.repR (hnoR ts hts)
        have hEqB := buildLinForm_cons_tnonInt C (qS := qS) (pk1 := pk1) (taggs := taggs)
          (tnonInts := tnonInts) (tnons := tnons) (tiNew := tiNew) tg.repQ (hnoQ tg htgMem)
        refine ⟨hc1, ?_, ?_⟩
        · intro tn htn S hS j hj hrf1 hrfEq
          rw [List.mem_sublists] at hS
          cases hS with
          | cons _ hSOld =>
            exact hrat tn htn _ (List.mem_sublists.mpr hSOld) j hj hrf1 hrfEq
          | cons_cons _ hSOld =>
            exfalso
            have h1 : tsigs.any (fun t =>
                taggs.any fun tg' =>
                  [false, true].any fun evenR =>
                    [false, true].any fun evenQ =>
                      let rf := forgeRep t.repR tg'.repQ evenR t.e (signCoeff evenQ)
                      (List.range qS).any fun k =>
                        decide (rf.coeff (1 + 2 * k) ≠ 0 ∧
                          tnons.any fun tn' => tnonInts.sublists.any fun S' =>
                            decide (rf.coeff (2 + 2 * k) -
                              (tn'.b * (tiNew.b * sublistProd S')) * rf.coeff (1 + 2 * k) = 0))) = true :=
              List.any_eq_true.mpr ⟨ts, hts, List.any_eq_true.mpr ⟨tg, htgMem,
                List.any_eq_true.mpr ⟨C.hasEvenY ts.R, by cases C.hasEvenY ts.R <;> simp,
                  List.any_eq_true.mpr ⟨C.hasEvenY tg.Q, by cases C.hasEvenY tg.Q <;> simp,
                    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true
                      ⟨hrf1, List.any_eq_true.mpr ⟨tn, htn,
                        List.any_eq_true.mpr ⟨_, List.mem_sublists.mpr hSOld,
                          decide_eq_true hrfEq⟩⟩⟩⟩⟩⟩⟩⟩
            rw [h1] at hnoG5F
            cases hnoG5F
        · intro hp hA hB
          have htrackEq : trackFormB qS pk1 taggs (tiNew :: tnonInts) tnons tg.L tg.repQ =
              trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ := by
            unfold trackFormB
            rw [allRatiosMatched_cons_tnonInt (hnoQ tg htgMem)]
          rw [htrackEq] at hp
          rw [hEqA] at hA ⊢
          rw [hEqB] at hB ⊢
          exact hsc hp hA hB
      slots_ok := fun j hj eq hs => by
        obtain ⟨tg, htg, tn, htn, tree, tgs, hsigned, hhead, hnested,
          hq0, hxeq, htp, ⟨tis, htisLen, htisMem, htisProd, htisMatch⟩,
          ha, hg, hgacc, hev, hin, hlk⟩ := hinv.slots_ok j hj eq hs
        exact ⟨tg, htg, tn, htn, tree, tgs, hsigned, hhead, hnested,
          hq0, hxeq, htp, ⟨tis, htisLen, fun ti hti => List.mem_cons_of_mem _ (htisMem ti hti),
            htisProd, htisMatch⟩,
          ha, hg, hgacc, hev, hin, hlk⟩ }

/-- Construct a fresh `TsigEntry` (matches `redQueryHsig` record shape). -/
def mkTsigEntry (dom : HsigDom X M) (R Q : E) (repR : AlgRep (ZMod n))
    (e : ZMod n) : TsigEntry n E X M :=
  ⟨dom, R, Q, repR, e⟩

/-- Preservation of `GuardInv` on a fresh `Tsig` draw `(dom, e)` when
`checkTsig = false`. -/
theorem guardInv_step_tsig {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {dom : HsigDom X M} {R Q : E} {repR : AlgRep (ZMod n)} {e : ZMod n}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (hdomFresh : dom ∉ hsig.map Prod.fst)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hnoBad : checkTsig C qS pk1 taggs tnonInts tnons hsig linForms dom R repR
      (matchedTaggOf C taggs Q)
      (buildLinForm C pk1 qS taggs tnonInts tnons repR)
      (match matchedTaggOf C taggs Q with
        | none => LinForm.mkCanon (n := n) (D := HsigDom X M) 0 []
        | some tg => buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ)
      e = false) :
    GuardInv C qS pk1 taggs tnonInts tnons
      (mkTsigEntry dom R Q repR e :: tsigs)
      ((dom, e) :: hsig)
      (newTsigForms C qS pk1 taggs tnonInts tnons dom R (matchedTaggOf C taggs Q)
        (buildLinForm C pk1 qS taggs tnonInts tnons repR)
        (match matchedTaggOf C taggs Q with
          | none => LinForm.mkCanon (n := n) (D := HsigDom X M) 0 []
          | some tg => buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ)
        e ++ linForms)
      tprods slots signed := by
  set matched := matchedTaggOf C taggs Q with hmatchedDef
  set formA := buildLinForm C pk1 qS taggs tnonInts tnons repR with hformADef
  set formB := match matched with
    | none => LinForm.mkCanon (n := n) (D := HsigDom X M) 0 []
    | some tg => buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ
  set tsNew := mkTsigEntry dom R Q repR e
  set hsig' := (dom, e) :: hsig
  set linForms' := newTsigForms C qS pk1 taggs tnonInts tnons dom R matched formA formB e ++ linForms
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
    change checkTsig C qS pk1 taggs tnonInts tnons hsig linForms dom R repR
      matched formA formB e = false at hnoBad
    unfold checkTsig at hnoBad
    cases hmt : matched <;> simp [hmt, hany] at hnoBad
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
      tagg_dag := hinv.tagg_dag
      tagg_no_self := hinv.tagg_no_self
      tagg_props := fun tg htg => by
        obtain ⟨h1, h2⟩ := hinv.tagg_props tg htg
        exact ⟨h1, fun hp => hsubLf _ (h2 hp)⟩
      tnon_b_ne_zero := hinv.tnon_b_ne_zero
      tnonInt_b_ne_zero := hinv.tnonInt_b_ne_zero
      tnonInt_sublists_prod_inj := hinv.tnonInt_sublists_prod_inj
      tnon_sublists_prod_inj := hinv.tnon_sublists_prod_inj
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
        have hformBTg : formB = buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ := by
          simp [formB, hmt]
        by_cases hcond : (trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ && decide (dom ∉ formA.keys) &&
            decide (dom ∉ formB.keys)) = true
        · simp only [hcond, ↓reduceIte, List.mem_singleton] at hNew
          subst hNew
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hpkIn, hnotA⟩, hnotB⟩ := hcond
          have htgMem : tg ∈ taggs := by
            have hmt' : matchedTaggOf C taggs Q = some tg := by
              rw [← hmatchedDef, hmt]
            simpa [matchedTaggOf] using List.mem_of_find?_eq_some hmt'
          have hfbMem : formB ∈ linForms := by
            rw [hformBTg]
            exact (hinv.tagg_props tg htgMem).2 hpkIn
          obtain ⟨hfbWf, _hfbOk⟩ := hinv.linForms_ok formB hfbMem
          have hfaWf : formA.Wf := buildLinForm_wf C pk1 qS taggs tnonInts tnons repR
          set eps := signCoeff (n := n) (C.hasEvenY R)
          set gQ := signCoeff (n := n) (C.hasEvenY tg.Q)
          set formD := LinForm.scaleAdd eps formA (e * gQ) formB
          refine ⟨LinForm.scaleAdd_wf eps formA (e * gQ) formB, ?_⟩
          have hnotD : dom ∉ formD.keys := LinForm.scaleAdd_not_mem_keys hnotA hnotB
          rw [LinForm.isResolved_cons_of_not_mem_keys hnotD,
            LinForm.eval_cons_of_not_mem_keys hnotD]
          intro hresD
          change checkTsig C qS pk1 taggs tnonInts tnons hsig linForms dom R repR
            matched formA formB e = false at hnoBad
          unfold checkTsig at hnoBad
          simp only [hmt, Bool.or_eq_false_iff] at hnoBad
          have hnoG6d := hnoBad.2
          have hcondTrue : (trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ && decide (dom ∉ formA.keys) &&
              decide (dom ∉ formB.keys)) = true := by
            simp [hpkIn, hnotA, hnotB]
          rw [hcondTrue] at hnoG6d
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnoG6d
          by_cases hresB : formB.isResolved hsig = true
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
              have hnot1B : d1 ∉ formB.keys := by
                intro hmB
                rw [LinForm.keys, List.mem_map] at hmB
                obtain ⟨q, hq, hqEq⟩ := hmB
                unfold LinForm.isResolved at hresB
                rw [List.all_eq_true] at hresB
                have hinB := hresB q hq
                rw [hqEq, hin1] at hinB
                cases hinB
              have hwB0 : formB.coeffOf d1 = 0 :=
                LinForm.coeffOf_eq_zero_of_not_mem_keys hnot1B
              have hwA : formA.coeffOf d1 = wA1 :=
                LinForm.coeffOf_eq_of_mem hfaWf hpA
              have hwA1nz : wA1 ≠ 0 := hfaWf.2 (d1, wA1) hpA
              have hd1Coeff : formD.coeffOf d1 ≠ 0 := by
                rw [LinForm.scaleAdd_coeffOf hfaWf hfbWf, hwA, hwB0, mul_zero, add_zero]
                intro hz
                have hsq := signCoeff_sq (n := n) (C.hasEvenY R)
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
            have hresBF : formB.isResolved hsig = false := Bool.eq_false_iff.mpr hresB
            rw [hresBF] at hnoG6d
            simp only [Bool.false_eq_true, ↓reduceIte] at hnoG6d
            cases hf1 : formB.terms.find? (fun p => !inTbl hsig p.1) with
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
              have hwB1 : formB.coeffOf d1 = wB1 :=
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
        · have hcondF : (trackFormB qS pk1 taggs tnonInts tnons tg.L tg.repQ && decide (dom ∉ formA.keys) &&
              decide (dom ∉ formB.keys)) = false := Bool.eq_false_iff.mpr hcond
          rw [hcondF] at hNew
          simp at hNew
    · obtain ⟨hwf, hok⟩ := hinv.linForms_ok F hOld
      exact ⟨hwf, LinForm.eval_ne_zero_cons hok hinFresh (hnoBadForms F hOld)⟩
  · intro ts hts
    rcases List.mem_cons.mp hts with rfl | hOld
    · refine ⟨hrepRLen, ?_⟩
      intro tg htg
      have htg' : matched = some tg := by
        simp only [tsNew, mkTsigEntry] at htg
        rwa [hmatchedDef]
      change checkTsig C qS pk1 taggs tnonInts tnons hsig linForms dom R repR
        matched formA formB e = false at hnoBad
      unfold checkTsig at hnoBad
      rw [htg'] at hnoBad
      simp only [Bool.or_eq_false_iff] at hnoBad
      obtain ⟨⟨⟨_, hnoG6a⟩, hnoG6b⟩, _⟩ := hnoBad
      simp only [List.any_eq_false, List.mem_range, decide_eq_true_eq, not_and,
        List.mem_append, List.mem_map, List.mem_flatMap] at hnoG6a hnoG6b
      have hformBEq : formB = buildLinForm C pk1 qS taggs tnonInts tnons tg.repQ := by
        simp only [formB, htg']
      have hratOfB : ∀ b : ZMod n,
          (b ∈ (tnons.flatMap fun tn => tnonInts.sublists.map fun S => tn.b * sublistProd S)) →
          ∀ j < qS,
            (tsigRepF C tsNew tg).coeff (1 + 2 * j) ≠ 0 →
            (tsigRepF C tsNew tg).coeff (2 + 2 * j) -
                b * (tsigRepF C tsNew tg).coeff (1 + 2 * j) = 0 →
              tsNew.repR.coeff (2 + 2 * j) - b * tsNew.repR.coeff (1 + 2 * j) = 0 ∧
                tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j) = 0 := by
        intro b hb j hj _ hrfEq
        have huQ0 : tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j) = 0 := by
          by_contra huQnz
          have hany :
              ((List.range qS).any fun k =>
                decide
                  (tg.repQ.coeff (2 + 2 * k) - b * tg.repQ.coeff (1 + 2 * k) ≠ 0 ∧
                    (forgeRep repR tg.repQ (C.hasEvenY R) e
                        (signCoeff (C.hasEvenY tg.Q))).coeff (2 + 2 * k) -
                      b * (forgeRep repR tg.repQ (C.hasEvenY R) e
                          (signCoeff (C.hasEvenY tg.Q))).coeff (1 + 2 * k) = 0)) =
                true :=
            List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨huQnz, hrfEq⟩⟩
          simp only [List.mem_flatMap, List.mem_map] at hb
          exact hnoG6a b hb hany
        refine ⟨?_, huQ0⟩
        have htgMem : tg ∈ taggs := by
          simpa [matchedTaggOf] using List.mem_of_find?_eq_some htg'
        have hqLen : tg.repQ.betas.length = 2 * qS + 1 :=
          (hinv.tagg_props tg htgMem).1
        have hlenEq : repR.betas.length = tg.repQ.betas.length :=
          hrepRLen.trans hqLen.symm
        have hc1 := forgeRep_coeff hlenEq (C.hasEvenY R) e
          (signCoeff (C.hasEvenY tg.Q)) (1 + 2 * j)
        have hc2 := forgeRep_coeff hlenEq (C.hasEvenY R) e
          (signCoeff (C.hasEvenY tg.Q)) (2 + 2 * j)
        change (forgeRep repR tg.repQ (C.hasEvenY R) e
          (signCoeff (C.hasEvenY tg.Q))).coeff (2 + 2 * j) -
          b * (forgeRep repR tg.repQ (C.hasEvenY R) e
            (signCoeff (C.hasEvenY tg.Q))).coeff (1 + 2 * j) = 0 at hrfEq
        rw [hc1, hc2] at hrfEq
        set eps := signCoeff (n := n) (C.hasEvenY R)
        set uR := repR.coeff (2 + 2 * j) - b * repR.coeff (1 + 2 * j)
        have hlin : eps * uR =
            (eps * repR.coeff (2 + 2 * j) +
              e * signCoeff (C.hasEvenY tg.Q) * tg.repQ.coeff (2 + 2 * j) -
              b * (eps * repR.coeff (1 + 2 * j) +
                e * signCoeff (C.hasEvenY tg.Q) * tg.repQ.coeff (1 + 2 * j))) -
            e * signCoeff (C.hasEvenY tg.Q) *
              (tg.repQ.coeff (2 + 2 * j) - b * tg.repQ.coeff (1 + 2 * j)) := by ring
        have hepsU0 : eps * uR = 0 := by rw [hlin, hrfEq, huQ0]; ring
        have hsq := signCoeff_sq (n := n) (C.hasEvenY R)
        calc uR = (eps * eps) * uR := by rw [hsq, one_mul]
          _ = eps * (eps * uR) := by ring
          _ = eps * 0 := by rw [hepsU0]
          _ = 0 := mul_zero _
      refine ⟨?_, ?_, ?_⟩
      · intro j hj hq1
        exact hnoG6b j hj hq1
      · intro tn htn S hS j hj hrf1 hrfEq
        exact hratOfB (tn.b * sublistProd S)
          (by simp [List.mem_flatMap, List.mem_map]; exact ⟨tn, htn, S, List.mem_sublists.mp hS, rfl⟩)
          j hj hrf1 hrfEq
      · intro hpk hkA hkB
        simp only [tsNew, mkTsigEntry] at hkA hkB ⊢
        rw [← hformADef] at hkA
        rw [← hformBEq] at hkB ⊢
        apply List.mem_append_left
        unfold newTsigForms
        simpa [htg', hpk, hkA, hkB, formA]
    · obtain ⟨hlen, hrest⟩ := hinv.tsig_props ts hOld
      refine ⟨hlen, fun tg htg => ?_⟩
      obtain ⟨hc1, hrat, hsc⟩ := hrest tg htg
      exact ⟨hc1, hrat, fun hp hk1 hk2 => hsubLf _ (hsc hp hk1 hk2)⟩
  · intro j hj eq hs
    obtain ⟨tg, htg, tn, htn, tree, tgs, hsigned, hhead, hnested,
      hq0, hxeq, hbeq, htis, ha, hg, hgacc, hev, hin, hlk⟩ := hinv.slots_ok j hj eq hs
    have hne : dom ≠ (C.x (tn.effR C), C.x tg.Q, tn.m) := inTbl_eq_false_ne hinFresh hin
    exact ⟨tg, htg, tn, htn, tree, tgs, hsigned, hhead, hnested,
      hq0, hxeq, hbeq, htis, ha, hg, hgacc, hev,
      by simp [hsig', hin],
      by rw [show hsig' = (dom, e) :: hsig from rfl, lookupTbl_cons_ne e hsig hne, hlk]⟩

end GuardInv

end Taproot.NestedEUF.Guards
