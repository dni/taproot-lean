import Taproot.MuSig2EUF
import Taproot.AOMDL
import Taproot.AGM

open OracleComp

/-!
# Explicit Schur linear-system solver for MuSig2 AGM extraction (ν = 2)

Implements the post-forgery discrete-logarithm extraction of Theorem 2
(ePrint 2020/1261, pp. 31–34) over challenge layout of width `2 * qS + 1`:

* Challenge `0` is the honest public key `pk₁ = x₀ · G`.
* Challenge pair `(1 + 2*j, 2 + 2*j)` (`j < qS`) is the `j`-th pre-allocated
  Round-1 signing nonce pair `(R_{j,1}, R_{j,2}) = (u_{j,1} · G, u_{j,2} · G)`.
* Each completed `Sign''` session `j` yields a linear equation
  `u_{j,1} = y_j - d_j * x₀ - b_j * u_{j,2}` with unit pivot `1` on `u_{j,1}`.
* Substituting active `u_{j,1}` into the BIP340 forgery equation
  `repF.dlog xs = s*` reduces the `(m + 1) × (2m + 1)` matrix `M` (eq. 22) in
  one algebraic step to a single scalar equation
  `delta0 * x₀ + ∑_j deltaSlot j * u_{j,2} = rhsY` (plus direct extraction if
  any inactive slot `j` has a nonzero coordinate in `repF`).
* Whenever `NonDeg` holds, `postForgeSolve` issues `2 * qS - m` well-typed unit
  `DLog` queries (bringing total `DLog` queries to `2 * qS < 2 * qS + 1`),
  solves for the single pivot by scalar division in `ZMod n`, back-substitutes
  `u_{j,1}`, and recovers the entire challenge secret vector `xs`.
-/

namespace Taproot.MuSig2EUF.Extraction

open Curve BIP340 MuSig2 MuSig2EUF
open AOMDL (AlgRep Wins winsBool InteractiveState interactiveWinsBool
  AomdlFullSpec queryDLog oracleDLog aomdlHandler)

/-! ## Parity scalar and 3-slot / embedded `Sign''` representations -/

section Reps

variable {n : ℕ}

/-- Parity factor `+1` for even `y`, `-1` for odd `y`. -/
def signCoeff (even : Bool) : ZMod n :=
  if even then 1 else -1

@[simp] theorem signCoeff_sq (even : Bool) :
    signCoeff (n := n) even * signCoeff (n := n) even = 1 := by
  cases even <;> simp [signCoeff]

/-- Local 3-challenge representation `[sk, k₁, k₂]` of an honest `partialSign`
scalar. -/
def partialSignRep (sess : Session n E) (a_honest g gacc : ZMod n)
    (evenR : Bool) : AlgRep (ZMod n) :=
  let ε := signCoeff (n := n) evenR
  { alpha0 := 0
    betas := [sess.e * a_honest * (g * gacc), ε, ε * sess.b] }

/-- Full-width (`2 * qS + 1`) representation of an honest `partialSign` scalar
for pre-allocated session slot `j < qS`. -/
def embedPartialSignRep (qS j : ℕ) (b e a g gacc : ZMod n) (evenR : Bool) :
    AlgRep (ZMod n) :=
  let len := 2 * qS + 1
  let ε := signCoeff (n := n) evenR
  ((AlgRep.unit len 0).smul (e * a * (g * gacc))).add
    (((AlgRep.unit len (1 + 2 * j)).smul ε).add
      ((AlgRep.unit len (2 + 2 * j)).smul (ε * b)))

@[simp] theorem embedPartialSignRep_betas_length (qS j : ℕ)
    (b e a g gacc : ZMod n) (evenR : Bool) :
    (embedPartialSignRep qS j b e a g gacc evenR).betas.length = 2 * qS + 1 := by
  simp [embedPartialSignRep]

theorem embedPartialSignRep_dlog (qS j : ℕ) (b e a g gacc : ZMod n) (evenR : Bool)
    (xs : List (ZMod n)) (hxs : xs.length = 2 * qS + 1) :
    (embedPartialSignRep qS j b e a g gacc evenR).dlog xs =
      e * a * (g * gacc) * (xs[0]?).getD 0 +
        signCoeff evenR * (xs[1 + 2 * j]?).getD 0 +
        signCoeff evenR * b * (xs[2 + 2 * j]?).getD 0 := by
  unfold embedPartialSignRep
  rw [AlgRep.dlog_add xs (by simp), AlgRep.dlog_add xs (by simp),
    AlgRep.dlog_smul, AlgRep.dlog_smul, AlgRep.dlog_smul,
    ← hxs, AlgRep.dlog_unit, AlgRep.dlog_unit, AlgRep.dlog_unit]
  ring

end Reps

section HonestSim

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E] (C : Curve n E X)

/-- Local 3-slot simulation identity (`[sk, k₁, k₂]`). -/
theorem simulate_sign_dlog_eq (aggCoef : List E → E → ZMod n)
    (ctx : KeyAggCtx n E) (pks : List E) (sess : Session n E) (sec : SecSigner n) :
    (partialSignRep sess (aggCoef pks (C.mulG sec.sk)) (gOf C ctx) ctx.gacc
      (C.hasEvenY sess.R)).dlog [sec.sk, sec.k₁, sec.k₂] =
      partialSign C aggCoef ctx pks sess sec := by
  unfold partialSignRep partialSign AlgRep.dlog signCoeff
  by_cases h : C.hasEvenY sess.R <;> simp [h] <;> ring

/-- Full-width (`2 * qS + 1`) simulation identity: on challenge vector `xs` of
length `2 * qS + 1`, `embedPartialSignRep` at slot `j < qS` evaluates to the
exact honest `partialSign` scalar for `⟨xs[0], xs[1 + 2*j], xs[2 + 2*j]⟩`. -/
theorem embedPartialSignRep_eq_partialSign (qS j : ℕ)
    (aggCoef : List E → E → ZMod n) (ctx : KeyAggCtx n E) (pks : List E)
    (sess : Session n E) (pk1 : E) (xs : List (ZMod n))
    (hxs : xs.length = 2 * qS + 1) (hx0 : C.mulG ((xs[0]?).getD 0) = pk1) :
    (embedPartialSignRep qS j sess.b sess.e (aggCoef pks pk1) (gOf C ctx) ctx.gacc
      (C.hasEvenY sess.R)).dlog xs =
      partialSign C aggCoef ctx pks sess
        ⟨(xs[0]?).getD 0, (xs[1 + 2 * j]?).getD 0, (xs[2 + 2 * j]?).getD 0⟩ := by
  rw [embedPartialSignRep_dlog _ _ _ _ _ _ _ _ xs hxs]
  unfold partialSign signCoeff
  dsimp only
  rw [hx0]
  by_cases h : C.hasEvenY sess.R <;> simp [h] <;> ring

end HonestSim

/-! ## BIP340 forgery equation in `ZMod n` -/

section ForgeEq

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] (C : Curve n E X)

/-- Combined representation `ε_R · repR + (e · g_Q) · repQ` whose discrete log
equals the forged Schnorr scalar `s*` whenever `BIP340.verify` succeeds. -/
def forgeRep (repR repQ : AlgRep (ZMod n)) (evenR : Bool) (e gQ : ZMod n) :
    AlgRep (ZMod n) :=
  (repR.smul (signCoeff evenR)).add (repQ.smul (e * gQ))

@[simp] theorem forgeRep_betas_length {repR repQ : AlgRep (ZMod n)} {len : ℕ}
    (hR : repR.betas.length = len) (hQ : repQ.betas.length = len)
    (evenR : Bool) (e gQ : ZMod n) :
    (forgeRep repR repQ evenR e gQ).betas.length = len := by
  simp [forgeRep, hR, hQ]

theorem forgeRep_coeff {repR repQ : AlgRep (ZMod n)}
    (h : repR.betas.length = repQ.betas.length)
    (evenR : Bool) (e gQ : ZMod n) (i : ℕ) :
    (forgeRep repR repQ evenR e gQ).coeff i =
      signCoeff evenR * repR.coeff i + e * gQ * repQ.coeff i := by
  unfold forgeRep
  rw [AGM.coeff_add (by simp [h]) i, AGM.coeff_smul, AGM.coeff_smul]

/-- **BIP340 verification implies the exact scalar forgery equation**:
if `R = repR.eval C (xs.map C.mulG) ≠ 0`, `Q = repQ.eval C (xs.map C.mulG) ≠ 0`,
and `BIP340.verify C challenge (C.x Q) m (C.x R, s) = true`, then `forgeRep.dlog xs = s`. -/
theorem forge_scalar_eq {xs : List (ZMod n)} {repR repQ : AlgRep (ZMod n)}
    {R Q : E} {m : M} {s : ZMod n} {challenge : X → X → M → ZMod n}
    (hR0 : R ≠ 0) (hQ0 : Q ≠ 0)
    (hRepR : repR.eval C (xs.map C.mulG) = R)
    (hRepQ : repQ.eval C (xs.map C.mulG) = Q)
    (hLen : repR.betas.length = repQ.betas.length)
    (hver : BIP340.verify C challenge (C.x Q) m (C.x R, s) = true) :
    (forgeRep repR repQ (C.hasEvenY R) (challenge (C.x R) (C.x Q) m)
      (signCoeff (C.hasEvenY Q))).dlog xs = s := by
  have hQd : Q = C.mulG (repQ.dlog xs) := by
    rw [← hRepQ, AlgRep.eval_eq_mulG_dlog]
  have hRd : R = C.mulG (repR.dlog xs) := by
    rw [← hRepR, AlgRep.eval_eq_mulG_dlog]
  have hLiftQ : C.liftX (C.x Q) =
      some (C.mulG (signCoeff (C.hasEvenY Q) * repQ.dlog xs)) := by
    cases hq : C.hasEvenY Q
    · have hneg0 : -Q ≠ 0 := neg_ne_zero.mpr hQ0
      have hnegEven : C.hasEvenY (-Q) = true := by
        rw [C.hasEvenY_neg Q hQ0, hq]; rfl
      have hl := C.liftX_x (-Q) hneg0 hnegEven
      rw [C.x_neg] at hl
      rw [hl]
      congr 1
      have hsc : signCoeff (n := n) false = -1 := rfl
      rw [hQd, hsc, neg_one_mul, map_neg]
    · have hl := C.liftX_x Q hQ0 hq
      rw [hl]
      congr 1
      have hsc : signCoeff (n := n) true = 1 := rfl
      rw [hQd, hsc, one_mul]
  unfold BIP340.verify at hver
  rw [hLiftQ] at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
  obtain ⟨⟨hRv0, hRvEven⟩, hRvX⟩ := hver
  set e := challenge (C.x R) (C.x Q) m
  set gQ := signCoeff (n := n) (C.hasEvenY Q)
  set Rver := C.mulG s - e.val • C.mulG (gQ * repQ.dlog xs)
  have hRver_mulG : Rver = C.mulG (s - e * (gQ * repQ.dlog xs)) := by
    simp only [Rver, C.val_smul_mulG, map_sub]
  have hRver_sign : Rver = C.mulG (signCoeff (C.hasEvenY R) * repR.dlog xs) := by
    rcases (AGM.x_eq_iff C hRv0 hR0).mp hRvX with hEq | hNeg
    · have hrEven : C.hasEvenY R = true := hEq ▸ hRvEven
      have hsc : signCoeff (n := n) true = 1 := rfl
      rw [hrEven, hEq, hRd, hsc, one_mul]
    · have hrOdd : C.hasEvenY R = false := by
        have h1 : C.hasEvenY (-R) = true := hNeg ▸ hRvEven
        rw [C.hasEvenY_neg R hR0] at h1
        cases hr : C.hasEvenY R
        · rfl
        · simp [hr] at h1
      have hsc : signCoeff (n := n) false = -1 := rfl
      rw [hrOdd, hNeg, hRd, hsc, neg_one_mul, map_neg]
  have hScalar : s - e * (gQ * repQ.dlog xs) =
      signCoeff (C.hasEvenY R) * repR.dlog xs :=
    C.mulG_injective (hRver_mulG.symm.trans hRver_sign)
  unfold forgeRep
  rw [AlgRep.dlog_add xs (by simp [hLen]), AlgRep.dlog_smul, AlgRep.dlog_smul]
  linear_combination -hScalar

end ForgeEq

/-! ## Schur elimination on `2 * qS + 1` variables -/

section Schur

variable {n : ℕ}

/-- Publicly recorded equation parameters from a completed `Sign''` query on
pre-allocated session slot `j`. -/
structure SessionEq (n : ℕ) where
  b : ZMod n
  e : ZMod n
  a : ZMod n
  g : ZMod n
  gacc : ZMod n
  evenR : Bool
  s : ZMod n

namespace SessionEq

def eps (eq : SessionEq n) : ZMod n := signCoeff eq.evenR

def d (eq : SessionEq n) : ZMod n :=
  eq.eps * (eq.e * eq.a * (eq.g * eq.gacc))

def y (eq : SessionEq n) : ZMod n :=
  eq.eps * eq.s

def rep (eq : SessionEq n) (qS j : ℕ) : AlgRep (ZMod n) :=
  embedPartialSignRep qS j eq.b eq.e eq.a eq.g eq.gacc eq.evenR

/-- Isolating `u_{j,1}` from the `j`-th `Sign''` `DLog` equation:
`u_{j,1} = y_j - d_j * x₀ - b_j * u_{j,2}`. -/
theorem u1_eq (eq : SessionEq n) {qS j : ℕ} {xs : List (ZMod n)}
    (hxs : xs.length = 2 * qS + 1)
    (hdlog : (eq.rep qS j).dlog xs = eq.s) :
    (xs[1 + 2 * j]?).getD 0 =
      eq.y - eq.d * (xs[0]?).getD 0 - eq.b * (xs[2 + 2 * j]?).getD 0 := by
  rw [rep, embedPartialSignRep_dlog _ _ _ _ _ _ _ _ xs hxs] at hdlog
  have hsq : signCoeff (n := n) eq.evenR * signCoeff (n := n) eq.evenR = 1 :=
    signCoeff_sq eq.evenR
  unfold y d eps
  have hmul : signCoeff (n := n) eq.evenR * eq.s =
      signCoeff (n := n) eq.evenR *
        (eq.e * eq.a * (eq.g * eq.gacc) * (xs[0]?).getD 0 +
          signCoeff eq.evenR * (xs[1 + 2 * j]?).getD 0 +
          signCoeff eq.evenR * eq.b * (xs[2 + 2 * j]?).getD 0) :=
    congrArg (signCoeff eq.evenR * ·) hdlog.symm
  linear_combination -hmul - (xs[1 + 2 * j]?).getD 0 * hsq -
    eq.b * (xs[2 + 2 * j]?).getD 0 * hsq

end SessionEq

/-- Reduced `x₀` coefficient after eliminating `u_{j,1}` for all active slots. -/
def delta0 (qS : ℕ) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n))) : ZMod n :=
  repF.coeff 0 -
    ((List.range qS).map fun j =>
      match (slots[j]?).getD none with
      | none => 0
      | some eq => repF.coeff (1 + 2 * j) * eq.d).sum

/-- Reduced `u_{j,2}` coefficient for slot `j` (`0` if inactive). -/
def deltaSlot (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n))) (j : ℕ) : ZMod n :=
  match (slots[j]?).getD none with
  | none => 0
  | some eq => repF.coeff (2 + 2 * j) - eq.b * repF.coeff (1 + 2 * j)

/-- Scalar right-hand side after substituting active `y_j` and queried inactive
`(u_{j,1}, u_{j,2})` pairs. -/
def rhsY (qS : ℕ) (sStar : ZMod n) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n)))
    (inactiveVals : List (ZMod n × ZMod n)) : ZMod n :=
  sStar - repF.alpha0 -
    ((List.range qS).map fun j =>
      match (slots[j]?).getD none with
      | some eq => repF.coeff (1 + 2 * j) * eq.y
      | none =>
        let uv := (inactiveVals[j]?).getD (0, 0)
        repF.coeff (1 + 2 * j) * uv.1 + repF.coeff (2 + 2 * j) * uv.2).sum

/-- Non-degeneracy predicate: either the Schur-reduced `(delta0, deltaSlot)`
has a nonzero entry, or some inactive slot `j < qS` (`slots[j] = none`) has a
nonzero coordinate in `repF`. -/
def NonDeg (qS : ℕ) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n))) : Prop :=
  delta0 qS repF slots ≠ 0 ∨
    (∃ j < qS, deltaSlot repF slots j ≠ 0) ∨
    (∃ j < qS, (slots[j]?).getD none = none ∧
      (repF.coeff (1 + 2 * j) ≠ 0 ∨ repF.coeff (2 + 2 * j) ≠ 0))

private theorem zipWith_mul_sum_eq_range (bs xs : List (ZMod n)) (len : ℕ)
    (hb : bs.length = len) (hx : xs.length = len) :
    (List.zipWith (· * ·) bs xs).sum =
      ((List.range len).map fun i => (bs[i]?).getD 0 * (xs[i]?).getD 0).sum := by
  congr 1
  apply List.ext_getElem (by simp [hb, hx])
  intro i hi1 _
  have hib : i < bs.length := by simp [hb] at hi1 ⊢; omega
  have hix : i < xs.length := by simp [hb] at hi1; omega
  simp [hib, hix]

private theorem sum_range_odd_pairs (qS : ℕ) (f : ℕ → ZMod n) :
    ((List.range (2 * qS + 1)).map f).sum =
      f 0 + ((List.range qS).map fun j => f (1 + 2 * j) + f (2 + 2 * j)).sum := by
  induction qS with
  | zero => simp
  | succ k ih =>
    have hlen : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [hlen, List.range_succ, List.range_succ, List.range_succ (n := k)]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ih]
    have h1 : 2 * k + 1 = 1 + 2 * k := by omega
    have h2 : 2 * k + 1 + 1 = 2 + 2 * k := by omega
    rw [h1, h2]
    ring

/-- Decomposition of `repF.dlog xs` into challenge `0` and the `qS` session pairs. -/
theorem dlog_pair_decomp (qS : ℕ) (repF : AlgRep (ZMod n)) (xs : List (ZMod n))
    (hr : repF.betas.length = 2 * qS + 1) (hx : xs.length = 2 * qS + 1) :
    repF.dlog xs =
      repF.alpha0 + repF.coeff 0 * (xs[0]?).getD 0 +
        ((List.range qS).map fun j =>
          repF.coeff (1 + 2 * j) * (xs[1 + 2 * j]?).getD 0 +
            repF.coeff (2 + 2 * j) * (xs[2 + 2 * j]?).getD 0).sum := by
  unfold AlgRep.dlog
  rw [zipWith_mul_sum_eq_range repF.betas xs (2 * qS + 1) hr hx,
    sum_range_odd_pairs qS]
  simp only [AlgRep.coeff]
  ring

theorem sum_map_add {α : Type} (l : List α) (f g : α → ZMod n) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; ring

theorem sum_map_mul_right {α : Type} (l : List α) (f : α → ZMod n) (c : ZMod n) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]; ring

/-- **Main Schur elimination identity**: substituting `SessionEq.u1_eq` for
active slots and `inactiveVals` for inactive slots reduces `repF.dlog xs = sStar`
to `delta0 * x₀ + ∑_j deltaSlot j * u_{j,2} = rhsY`. -/
theorem schur_identity (qS : ℕ) (sStar : ZMod n) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n)))
    (inactiveVals : List (ZMod n × ZMod n))
    (xs : List (ZMod n))
    (hr : repF.betas.length = 2 * qS + 1)
    (hx : xs.length = 2 * qS + 1)
    (hforge : repF.dlog xs = sStar)
    (hactive : ∀ j < qS, ∀ eq, (slots[j]?).getD none = some eq →
      (eq.rep qS j).dlog xs = eq.s)
    (hinactive : ∀ j < qS, (slots[j]?).getD none = none →
      (inactiveVals[j]?).getD (0, 0) =
        ((xs[1 + 2 * j]?).getD 0, (xs[2 + 2 * j]?).getD 0)) :
    delta0 qS repF slots * (xs[0]?).getD 0 +
      ((List.range qS).map fun j =>
        deltaSlot repF slots j * (xs[2 + 2 * j]?).getD 0).sum =
      rhsY qS sStar repF slots inactiveVals := by
  have hterm :
      ((List.range qS).map fun j =>
          repF.coeff (1 + 2 * j) * (xs[1 + 2 * j]?).getD 0 +
            repF.coeff (2 + 2 * j) * (xs[2 + 2 * j]?).getD 0) =
      ((List.range qS).map fun j =>
        ((match (slots[j]?).getD none with
          | some eq => repF.coeff (1 + 2 * j) * eq.y
          | none =>
            let uv := (inactiveVals[j]?).getD (0, 0)
            repF.coeff (1 + 2 * j) * uv.1 + repF.coeff (2 + 2 * j) * uv.2) +
        (-(match (slots[j]?).getD none with
          | none => (0 : ZMod n)
          | some eq => repF.coeff (1 + 2 * j) * eq.d) * (xs[0]?).getD 0 +
          deltaSlot repF slots j * (xs[2 + 2 * j]?).getD 0))) := by
    apply List.map_congr_left
    intro j hj
    have hjlt : j < qS := List.mem_range.mp hj
    cases hs : (slots[j]?).getD none with
    | none =>
      have hi := hinactive j hjlt hs
      simp [deltaSlot, hs, hi]
    | some eq =>
      have hu1 := eq.u1_eq hx (hactive j hjlt eq hs)
      simp only [deltaSlot, hs, hu1]
      ring
  have hd := dlog_pair_decomp qS repF xs hr hx
  rw [hforge, hterm, sum_map_add, sum_map_add] at hd
  have hmul :
      ((List.range qS).map fun j =>
        -(match (slots[j]?).getD none with
          | none => (0 : ZMod n)
          | some eq => repF.coeff (1 + 2 * j) * eq.d) * (xs[0]?).getD 0).sum =
      -((List.range qS).map fun j =>
        match (slots[j]?).getD none with
        | none => (0 : ZMod n)
        | some eq => repF.coeff (1 + 2 * j) * eq.d).sum * (xs[0]?).getD 0 := by
    have hneg : ∀ (l : List ℕ) (g : ℕ → ZMod n),
        (l.map fun j => -g j * (xs[0]?).getD 0).sum = -(l.map g).sum * (xs[0]?).getD 0 := by
      intro l g
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
        ring
    exact hneg _ _
  rw [hmul] at hd
  unfold delta0 rhsY
  linear_combination -hd

/-- Interleave `[(u_{0,1}, u_{0,2}), ...]` into `[u_{0,1}, u_{0,2}, ...]`. -/
def flattenPairs : List (ZMod n × ZMod n) → List (ZMod n)
  | [] => []
  | (u1, u2) :: ps => u1 :: u2 :: flattenPairs ps

@[simp] theorem flattenPairs_length (ps : List (ZMod n × ZMod n)) :
    (flattenPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨u1, u2⟩
    simp only [flattenPairs, List.length_cons, ih]
    omega

/-- Assemble `x₀` and the `qS` nonce pairs into a challenge vector of length
`2 * qS + 1`. -/
def assembleSecrets (x0 : ZMod n) (pairs : List (ZMod n × ZMod n)) : List (ZMod n) :=
  x0 :: flattenPairs pairs

theorem assembleSecrets_eq_xs (x0 : ZMod n) (pairs : List (ZMod n × ZMod n))
    (xs : List (ZMod n))
    (hlen : xs.length = 2 * pairs.length + 1)
    (hx0 : x0 = (xs[0]?).getD 0)
    (hpairs : ∀ j (hj : j < pairs.length),
      pairs[j] = ((xs[1 + 2 * j]?).getD 0, (xs[2 + 2 * j]?).getD 0)) :
    assembleSecrets x0 pairs = xs := by
  unfold assembleSecrets
  induction pairs generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.length_cons, List.length_nil] at hlen
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      simp at hx0
      simp [flattenPairs, hx0]
  | cons p ps ih =>
    rcases p with ⟨p1, p2⟩
    cases xs with
    | nil => simp at hlen
    | cons a rest1 =>
      cases rest1 with
      | nil => simp at hlen
      | cons b rest2 =>
        cases rest2 with
        | nil => simp at hlen
        | cons c rest3 =>
          have hp0 := hpairs 0 (by simp)
          simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at hp0
          have hp0' : (p1, p2) = (b, c) := by simpa using hp0
          injection hp0' with hp1 hp2
          subst hp1 hp2
          have htail : x0 :: flattenPairs ps = a :: rest3 := by
            apply ih (a :: rest3)
            · simp only [List.length_cons] at hlen ⊢; omega
            · simpa using hx0
            · intro j hj
              have hps := hpairs (j + 1) (by simp; omega)
              have h1 : 1 + 2 * (j + 1) = Nat.succ (Nat.succ (Nat.succ (2 * j))) := by omega
              have h2 : 2 + 2 * (j + 1) = Nat.succ (Nat.succ (Nat.succ (1 + 2 * j))) := by omega
              have h1' : 1 + 2 * j = Nat.succ (2 * j) := by omega
              have h2' : 2 + 2 * j = Nat.succ (1 + 2 * j) := by omega
              rw [List.getElem_cons_succ, h1, h2] at hps
              simp only [List.getElem?_cons_succ] at hps
              rw [h1', h2']
              simp only [List.getElem?_cons_succ]
              exact hps
          injection htail with ha hfl
          subst ha
          simp [flattenPairs, hfl]

theorem sum_range_split_eq (qS jStar : ℕ) (hjStar : jStar < qS)
    (f : ℕ → ZMod n) :
    ((List.range qS).map f).sum =
      f jStar + ((List.range qS).map fun j => if j = jStar then 0 else f j).sum := by
  have h1 : ((List.range qS).map f) =
      ((List.range qS).map fun j =>
        (if j = jStar then f j else 0) + (if j = jStar then 0 else f j)) := by
    apply List.map_congr_left
    intro j _
    by_cases h : j = jStar <;> simp [h]
  rw [h1, sum_map_add]
  congr 1
  clear h1
  induction qS with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases hk : k = jStar
    · subst hk
      have hzero : ((List.range k).map fun j => if j = k then f j else 0).sum = 0 := by
        have hmap0 : ((List.range k).map fun j => if j = k then f j else 0) =
            (List.range k).map (fun _ => (0 : ZMod n)) := by
          apply List.map_congr_left
          intro j hj
          have hne : j ≠ k := Nat.ne_of_lt (List.mem_range.mp hj)
          simp [hne]
        rw [hmap0]
        simp
      simp [hzero]
    · have hlt : jStar < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjStar) (Ne.symm hk)
      rw [ih hlt]
      simp [hk]

end Schur

/-! ## Pivot selection, post-forge `DLog` queries, and secret reconstruction -/

section Solver

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]

instance : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩

/-- Selected pivot variable in `{x₀} ∪ {u_{j,2} | j active} ∪ {u_{j,1}, u_{j,2} | j inactive}`. -/
inductive Pivot where
  | key0
  | slot (j : ℕ)
  | inact1 (j : ℕ)
  | inact2 (j : ℕ)
  deriving DecidableEq

/-- Choose a nonzero pivot from `delta0`, active `deltaSlot`, or an inactive
coordinate of `repF`. -/
def choosePivot (qS : ℕ) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n))) : Pivot :=
  if delta0 qS repF slots ≠ 0 then
    .key0
  else
    match (List.range qS).find? (fun j => decide (deltaSlot repF slots j ≠ 0)) with
    | some j => .slot j
    | none =>
      match (List.range qS).find? (fun j =>
          ((slots[j]?).getD none).isNone && decide (repF.coeff (1 + 2 * j) ≠ 0)) with
      | some j => .inact1 j
      | none =>
        match (List.range qS).find? (fun j =>
            ((slots[j]?).getD none).isNone && decide (repF.coeff (2 + 2 * j) ≠ 0)) with
        | some j => .inact2 j
        | none => .key0

theorem choosePivot_spec {qS : ℕ} {repF : AlgRep (ZMod n)}
    {slots : List (Option (SessionEq n))}
    (hnd : NonDeg qS repF slots) :
    (choosePivot qS repF slots = .key0 ∧ delta0 qS repF slots ≠ 0) ∨
      (∃ j < qS, choosePivot qS repF slots = .slot j ∧
        deltaSlot repF slots j ≠ 0 ∧ ((slots[j]?).getD none).isSome = true) ∨
      (∃ j < qS, choosePivot qS repF slots = .inact1 j ∧
        (slots[j]?).getD none = none ∧ repF.coeff (1 + 2 * j) ≠ 0) ∨
      (∃ j < qS, choosePivot qS repF slots = .inact2 j ∧
        (slots[j]?).getD none = none ∧ repF.coeff (2 + 2 * j) ≠ 0) := by
  unfold choosePivot
  by_cases hd0 : delta0 qS repF slots ≠ 0
  · simp [hd0]
  · simp only [hd0, ↓reduceIte]
    cases hf1 : (List.range qS).find? (fun j => decide (deltaSlot repF slots j ≠ 0)) with
    | some j =>
      have hmem : j ∈ List.range qS := List.mem_of_find?_eq_some hf1
      have hpred : deltaSlot repF slots j ≠ 0 :=
        of_decide_eq_true (List.find?_some (p := fun j => decide (deltaSlot repF slots j ≠ 0)) hf1)
      have hisSome : ((slots[j]?).getD none).isSome = true := by
        cases hs : (slots[j]?).getD none with
        | none => exfalso; apply hpred; simp [deltaSlot, hs]
        | some _ => rfl
      exact Or.inr (Or.inl ⟨j, List.mem_range.mp hmem, rfl, hpred, hisSome⟩)
    | none =>
      cases hf2 : (List.range qS).find? (fun j =>
          ((slots[j]?).getD none).isNone && decide (repF.coeff (1 + 2 * j) ≠ 0)) with
      | some j =>
        have hmem : j ∈ List.range qS := List.mem_of_find?_eq_some hf2
        have hp := List.find?_some (p := fun j =>
          ((slots[j]?).getD none).isNone && decide (repF.coeff (1 + 2 * j) ≠ 0)) hf2
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hp
        exact Or.inr (Or.inr (Or.inl ⟨j, List.mem_range.mp hmem, rfl, hp.1, hp.2⟩))
      | none =>
        cases hf3 : (List.range qS).find? (fun j =>
            ((slots[j]?).getD none).isNone && decide (repF.coeff (2 + 2 * j) ≠ 0)) with
        | some j =>
          have hmem : j ∈ List.range qS := List.mem_of_find?_eq_some hf3
          have hp := List.find?_some (p := fun j =>
          ((slots[j]?).getD none).isNone && decide (repF.coeff (2 + 2 * j) ≠ 0)) hf3
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hp
          exact Or.inr (Or.inr (Or.inr ⟨j, List.mem_range.mp hmem, rfl, hp.1, hp.2⟩))
        | none =>
          exfalso
          rw [List.find?_eq_none] at hf1 hf2 hf3
          rcases hnd with h0 | ⟨j, hj, hdj⟩ | ⟨j, hj, hnone, hc1 | hc2⟩
          · exact hd0 h0
          · exact hf1 j (List.mem_range.mpr hj) (decide_eq_true hdj)
          · exact hf2 j (List.mem_range.mpr hj) (by simp [hnone, hc1])
          · exact hf3 j (List.mem_range.mpr hj) (by simp [hnone, hc2])

/-- Known pair for slot `j` when `x0` and `u2` are already known (used in the
inactive-pivot cases on `j ≠ jStar`). -/
def knownPairAt (slots : List (Option (SessionEq n)))
    (inactiveVals : List (ZMod n × ZMod n))
    (x0Known : ZMod n) (u2Known : List (ZMod n)) (j : ℕ) : ZMod n × ZMod n :=
  match (slots[j]?).getD none with
  | none => (inactiveVals[j]?).getD (0, 0)
  | some eq =>
    let u2 := (u2Known[j]?).getD 0
    (eq.y - eq.d * x0Known - eq.b * u2, u2)

/-- Weighted coordinate sum for slot `j` in the inactive-pivot branches. -/
def inactSlotTerm (repF : AlgRep (ZMod n)) (slots : List (Option (SessionEq n)))
    (inactiveVals : List (ZMod n × ZMod n))
    (x0Known : ZMod n) (u2Known : List (ZMod n)) (j : ℕ) : ZMod n :=
  let p := knownPairAt slots inactiveVals x0Known u2Known j
  repF.coeff (1 + 2 * j) * p.1 + repF.coeff (2 + 2 * j) * p.2

/-- Pure reconstruction of all `2 * qS + 1` secret scalars from `inactiveVals`,
`x0Known`, and `u2Known`. -/
def reconstructSecrets (qS : ℕ) (sStar : ZMod n) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n))) (piv : Pivot)
    (inactiveVals : List (ZMod n × ZMod n))
    (x0Known : ZMod n) (u2Known : List (ZMod n)) : List (ZMod n) :=
  match piv with
  | .key0 =>
    let Y := rhsY qS sStar repF slots inactiveVals
    let sumOther := ((List.range qS).map fun j =>
      deltaSlot repF slots j * (u2Known[j]?).getD 0).sum
    let x0Rec := (Y - sumOther) / delta0 qS repF slots
    let pairs := (List.range qS).map fun j =>
      match (slots[j]?).getD none with
      | none => (inactiveVals[j]?).getD (0, 0)
      | some eq =>
        let u2 := (u2Known[j]?).getD 0
        (eq.y - eq.d * x0Rec - eq.b * u2, u2)
    assembleSecrets x0Rec pairs
  | .slot jStar =>
    let Y := rhsY qS sStar repF slots inactiveVals
    let sumOther := ((List.range qS).map fun j =>
      if j = jStar then 0 else deltaSlot repF slots j * (u2Known[j]?).getD 0).sum
    let u2Star := (Y - delta0 qS repF slots * x0Known - sumOther) /
      deltaSlot repF slots jStar
    let pairs := (List.range qS).map fun j =>
      match (slots[j]?).getD none with
      | none => (inactiveVals[j]?).getD (0, 0)
      | some eq =>
        let u2 := if j = jStar then u2Star else (u2Known[j]?).getD 0
        (eq.y - eq.d * x0Known - eq.b * u2, u2)
    assembleSecrets x0Known pairs
  | .inact1 jStar =>
    let sumOther := ((List.range qS).map fun j =>
      if j = jStar then 0
      else inactSlotTerm repF slots inactiveVals x0Known u2Known j).sum
    let u2Star := ((inactiveVals[jStar]?).getD (0, 0)).2
    let u1Star := (sStar - repF.alpha0 - repF.coeff 0 * x0Known -
      sumOther - repF.coeff (2 + 2 * jStar) * u2Star) / repF.coeff (1 + 2 * jStar)
    let pairs := (List.range qS).map fun j =>
      if j = jStar then (u1Star, u2Star)
      else knownPairAt slots inactiveVals x0Known u2Known j
    assembleSecrets x0Known pairs
  | .inact2 jStar =>
    let sumOther := ((List.range qS).map fun j =>
      if j = jStar then 0
      else inactSlotTerm repF slots inactiveVals x0Known u2Known j).sum
    let u1Star := ((inactiveVals[jStar]?).getD (0, 0)).1
    let u2Star := (sStar - repF.alpha0 - repF.coeff 0 * x0Known -
      sumOther - repF.coeff (1 + 2 * jStar) * u1Star) / repF.coeff (2 + 2 * jStar)
    let pairs := (List.range qS).map fun j =>
      if j = jStar then (u1Star, u2Star)
      else knownPairAt slots inactiveVals x0Known u2Known j
    assembleSecrets x0Known pairs

/-- Deterministic correctness of `reconstructSecrets` when `NonDeg` holds. -/
theorem reconstructSecrets_eq_xs (qS : ℕ) (sStar : ZMod n) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n)))
    (inactiveVals : List (ZMod n × ZMod n))
    (x0Known : ZMod n) (u2Known xs : List (ZMod n))
    (hr : repF.betas.length = 2 * qS + 1)
    (hx : xs.length = 2 * qS + 1)
    (hforge : repF.dlog xs = sStar)
    (hnd : NonDeg qS repF slots)
    (hactive : ∀ j < qS, ∀ eq, (slots[j]?).getD none = some eq →
      (eq.rep qS j).dlog xs = eq.s)
    (hinact1 : ∀ j < qS, (slots[j]?).getD none = none →
      choosePivot qS repF slots ≠ .inact1 j →
        ((inactiveVals[j]?).getD (0, 0)).1 = (xs[1 + 2 * j]?).getD 0)
    (hinact2 : ∀ j < qS, (slots[j]?).getD none = none →
      choosePivot qS repF slots ≠ .inact2 j →
        ((inactiveVals[j]?).getD (0, 0)).2 = (xs[2 + 2 * j]?).getD 0)
    (hx0Known : choosePivot qS repF slots ≠ .key0 → x0Known = (xs[0]?).getD 0)
    (hu2Known : ∀ j < qS, ((slots[j]?).getD none).isSome = true →
      choosePivot qS repF slots ≠ .slot j →
        (u2Known[j]?).getD 0 = (xs[2 + 2 * j]?).getD 0) :
    reconstructSecrets qS sStar repF slots (choosePivot qS repF slots)
      inactiveVals x0Known u2Known = xs := by
  rcases choosePivot_spec hnd with
      ⟨hpiv, hd0⟩ |
      ⟨jStar, hjStar, hpiv, hdjStar, hisSomeStar⟩ |
      ⟨jStar, hjStar, hpiv, hnoneStar, hc1Star⟩ |
      ⟨jStar, hjStar, hpiv, hnoneStar, hc2Star⟩
  · have hinactBoth : ∀ j < qS, (slots[j]?).getD none = none →
        (inactiveVals[j]?).getD (0, 0) =
          ((xs[1 + 2 * j]?).getD 0, (xs[2 + 2 * j]?).getD 0) := by
      intro j hj hs
      ext
      · exact hinact1 j hj hs (by rw [hpiv]; intro h; nomatch h)
      · exact hinact2 j hj hs (by rw [hpiv]; intro h; nomatch h)
    have hschur := schur_identity qS sStar repF slots inactiveVals xs hr hx
      hforge hactive hinactBoth
    unfold reconstructSecrets
    rw [hpiv]
    have hsum :
        ((List.range qS).map fun j => deltaSlot repF slots j * (u2Known[j]?).getD 0).sum =
        ((List.range qS).map fun j => deltaSlot repF slots j * (xs[2 + 2 * j]?).getD 0).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      have hjlt : j < qS := List.mem_range.mp hj
      cases hs : (slots[j]?).getD none with
      | none => simp [deltaSlot, hs]
      | some _ =>
        rw [hu2Known j hjlt (by simp [hs]) (by rw [hpiv]; intro h; nomatch h)]
    have hx0Rec :
        (rhsY qS sStar repF slots inactiveVals -
          ((List.range qS).map fun j => deltaSlot repF slots j * (u2Known[j]?).getD 0).sum) /
          delta0 qS repF slots = (xs[0]?).getD 0 := by
      rw [hsum, div_eq_iff hd0]
      linear_combination -hschur
    apply assembleSecrets_eq_xs
    · simp [hx]
    · exact hx0Rec
    · intro j hj
      simp only [List.length_map, List.length_range] at hj
      rw [List.getElem_map, List.getElem_range]
      cases hs : (slots[j]?).getD none with
      | none => simpa [hs] using hinactBoth j hj hs
      | some eq =>
        have hu2 := hu2Known j hj (by simp [hs]) (by rw [hpiv]; intro h; nomatch h)
        have hu1 := eq.u1_eq hx (hactive j hj eq hs)
        dsimp only
        rw [hx0Rec, hu2, ← hu1]
  · have hinactBoth : ∀ j < qS, (slots[j]?).getD none = none →
        (inactiveVals[j]?).getD (0, 0) =
          ((xs[1 + 2 * j]?).getD 0, (xs[2 + 2 * j]?).getD 0) := by
      intro j hj hs
      ext
      · exact hinact1 j hj hs (by rw [hpiv]; intro h; nomatch h)
      · exact hinact2 j hj hs (by rw [hpiv]; intro h; nomatch h)
    have hschur := schur_identity qS sStar repF slots inactiveVals xs hr hx
      hforge hactive hinactBoth
    have hx0' : x0Known = (xs[0]?).getD 0 := hx0Known (by rw [hpiv]; intro h; nomatch h)
    subst hx0'
    unfold reconstructSecrets
    rw [hpiv]
    have hsumOther :
        ((List.range qS).map fun j =>
          if j = jStar then 0 else deltaSlot repF slots j * (u2Known[j]?).getD 0).sum =
        ((List.range qS).map fun j =>
          if j = jStar then 0 else deltaSlot repF slots j * (xs[2 + 2 * j]?).getD 0).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      have hjlt : j < qS := List.mem_range.mp hj
      by_cases hjeq : j = jStar
      · simp [hjeq]
      · simp only [hjeq, ↓reduceIte]
        cases hs : (slots[j]?).getD none with
        | none => simp [deltaSlot, hs]
        | some _ =>
          rw [hu2Known j hjlt (by simp [hs])
            (by rw [hpiv]; intro h; injection h with h'; exact hjeq h'.symm)]
    have hsplit := sum_range_split_eq qS jStar hjStar
      (fun j => deltaSlot repF slots j * (xs[2 + 2 * j]?).getD 0)
    have hu2Star :
        (rhsY qS sStar repF slots inactiveVals -
          delta0 qS repF slots * (xs[0]?).getD 0 -
          ((List.range qS).map fun j =>
            if j = jStar then 0 else deltaSlot repF slots j * (u2Known[j]?).getD 0).sum) /
          deltaSlot repF slots jStar = (xs[2 + 2 * jStar]?).getD 0 := by
      rw [hsumOther, div_eq_iff hdjStar]
      linear_combination -hschur + hsplit
    apply assembleSecrets_eq_xs
    · simp [hx]
    · rfl
    · intro j hj
      simp only [List.length_map, List.length_range] at hj
      rw [List.getElem_map, List.getElem_range]
      cases hs : (slots[j]?).getD none with
      | none => simpa [hs] using hinactBoth j hj hs
      | some eq =>
        have hu1 := eq.u1_eq hx (hactive j hj eq hs)
        by_cases hjeq : j = jStar
        · subst hjeq
          simp only [↓reduceIte]
          rw [hu2Star, ← hu1]
        · simp only [hjeq, ↓reduceIte]
          have hu2 := hu2Known j hj (by simp [hs])
            (by rw [hpiv]; intro h; injection h with h'; exact hjeq h'.symm)
          rw [hu2, ← hu1]
  · have hx0' : x0Known = (xs[0]?).getD 0 := hx0Known (by rw [hpiv]; intro h; nomatch h)
    subst hx0'
    unfold reconstructSecrets
    rw [hpiv]
    have hpairOther : ∀ j < qS, j ≠ jStar →
        knownPairAt slots inactiveVals ((xs[0]?).getD 0) u2Known j =
          ((xs[1 + 2 * j]?).getD 0, (xs[2 + 2 * j]?).getD 0) := by
      intro j hj hne
      unfold knownPairAt
      cases hs : (slots[j]?).getD none with
      | none =>
        ext
        · exact hinact1 j hj hs
            (by rw [hpiv]; intro h; injection h with h'; exact hne h'.symm)
        · exact hinact2 j hj hs (by rw [hpiv]; intro h; nomatch h)
      | some eq =>
        have hu2 := hu2Known j hj (by simp [hs]) (by rw [hpiv]; intro h; nomatch h)
        have hu1 := eq.u1_eq hx (hactive j hj eq hs)
        dsimp only
        rw [hu2, ← hu1]
    have hu2Star : ((inactiveVals[jStar]?).getD (0, 0)).2 = (xs[2 + 2 * jStar]?).getD 0 :=
      hinact2 jStar hjStar hnoneStar (by rw [hpiv]; intro h; nomatch h)
    have hsumOther :
        ((List.range qS).map fun j =>
          if j = jStar then 0
          else inactSlotTerm repF slots inactiveVals ((xs[0]?).getD 0) u2Known j).sum =
        ((List.range qS).map fun j =>
          if j = jStar then 0 else
            repF.coeff (1 + 2 * j) * (xs[1 + 2 * j]?).getD 0 +
              repF.coeff (2 + 2 * j) * (xs[2 + 2 * j]?).getD 0).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      by_cases hjeq : j = jStar
      · simp [hjeq]
      · simp [hjeq, inactSlotTerm, hpairOther j (List.mem_range.mp hj) hjeq]
    have hd := dlog_pair_decomp qS repF xs hr hx
    have hsplit := sum_range_split_eq qS jStar hjStar
      (fun j => repF.coeff (1 + 2 * j) * (xs[1 + 2 * j]?).getD 0 +
        repF.coeff (2 + 2 * j) * (xs[2 + 2 * j]?).getD 0)
    rw [hforge, hsplit] at hd
    have hu1Star :
        (sStar - repF.alpha0 - repF.coeff 0 * (xs[0]?).getD 0 -
          ((List.range qS).map fun j =>
            if j = jStar then 0
            else inactSlotTerm repF slots inactiveVals ((xs[0]?).getD 0) u2Known j).sum -
          repF.coeff (2 + 2 * jStar) * ((inactiveVals[jStar]?).getD (0, 0)).2) /
          repF.coeff (1 + 2 * jStar) = (xs[1 + 2 * jStar]?).getD 0 := by
      rw [hsumOther, hu2Star, div_eq_iff hc1Star]
      linear_combination hd
    apply assembleSecrets_eq_xs
    · simp [hx]
    · rfl
    · intro j hj
      simp only [List.length_map, List.length_range] at hj
      rw [List.getElem_map, List.getElem_range]
      by_cases hjeq : j = jStar
      · subst hjeq
        simp only [↓reduceIte]
        exact Prod.ext hu1Star hu2Star
      · simp [hjeq, hpairOther j hj hjeq]
  · have hx0' : x0Known = (xs[0]?).getD 0 := hx0Known (by rw [hpiv]; intro h; nomatch h)
    subst hx0'
    unfold reconstructSecrets
    rw [hpiv]
    have hpairOther : ∀ j < qS, j ≠ jStar →
        knownPairAt slots inactiveVals ((xs[0]?).getD 0) u2Known j =
          ((xs[1 + 2 * j]?).getD 0, (xs[2 + 2 * j]?).getD 0) := by
      intro j hj hne
      unfold knownPairAt
      cases hs : (slots[j]?).getD none with
      | none =>
        ext
        · exact hinact1 j hj hs (by rw [hpiv]; intro h; nomatch h)
        · exact hinact2 j hj hs
            (by rw [hpiv]; intro h; injection h with h'; exact hne h'.symm)
      | some eq =>
        have hu2 := hu2Known j hj (by simp [hs]) (by rw [hpiv]; intro h; nomatch h)
        have hu1 := eq.u1_eq hx (hactive j hj eq hs)
        dsimp only
        rw [hu2, ← hu1]
    have hu1Star : ((inactiveVals[jStar]?).getD (0, 0)).1 = (xs[1 + 2 * jStar]?).getD 0 :=
      hinact1 jStar hjStar hnoneStar (by rw [hpiv]; intro h; nomatch h)
    have hsumOther :
        ((List.range qS).map fun j =>
          if j = jStar then 0
          else inactSlotTerm repF slots inactiveVals ((xs[0]?).getD 0) u2Known j).sum =
        ((List.range qS).map fun j =>
          if j = jStar then 0 else
            repF.coeff (1 + 2 * j) * (xs[1 + 2 * j]?).getD 0 +
              repF.coeff (2 + 2 * j) * (xs[2 + 2 * j]?).getD 0).sum := by
      congr 1
      apply List.map_congr_left
      intro j hj
      by_cases hjeq : j = jStar
      · simp [hjeq]
      · simp [hjeq, inactSlotTerm, hpairOther j (List.mem_range.mp hj) hjeq]
    have hd := dlog_pair_decomp qS repF xs hr hx
    have hsplit := sum_range_split_eq qS jStar hjStar
      (fun j => repF.coeff (1 + 2 * j) * (xs[1 + 2 * j]?).getD 0 +
        repF.coeff (2 + 2 * j) * (xs[2 + 2 * j]?).getD 0)
    rw [hforge, hsplit] at hd
    have hu2Star :
        (sStar - repF.alpha0 - repF.coeff 0 * (xs[0]?).getD 0 -
          ((List.range qS).map fun j =>
            if j = jStar then 0
            else inactSlotTerm repF slots inactiveVals ((xs[0]?).getD 0) u2Known j).sum -
          repF.coeff (1 + 2 * jStar) * ((inactiveVals[jStar]?).getD (0, 0)).1) /
          repF.coeff (2 + 2 * jStar) = (xs[2 + 2 * jStar]?).getD 0 := by
      rw [hsumOther, hu1Star, div_eq_iff hc2Star]
      linear_combination hd
    apply assembleSecrets_eq_xs
    · simp [hx]
    · rfl
    · intro j hj
      simp only [List.length_map, List.length_range] at hj
      rw [List.getElem_map, List.getElem_range]
      by_cases hjeq : j = jStar
      · subst hjeq
        simp only [↓reduceIte]
        exact Prod.ext hu1Star hu2Star
      · simp [hjeq, hpairOther j hj hjeq]

/-- Query a list of indices via unit `DLog` representations of width `len`. -/
def queryUnitIndices (len : ℕ) :
    List ℕ → OracleComp (AomdlFullSpec n E) (List (ZMod n))
  | [] => pure []
  | idx :: rest => do
    let o ← queryDLog (E := E) (AlgRep.unit len idx)
    let tl ← queryUnitIndices len rest
    pure (o.getD 0 :: tl)

/-- Run `queryUnitIndices` under `aomdlHandler`: deterministic lookup of `st.xs`
appending `idxs.length` well-typed unit representations. -/
theorem simulate_queryUnitIndices (C : Curve n E X) (idxs : List ℕ)
    (st : InteractiveState n) :
    (simulateQ (aomdlHandler C) (queryUnitIndices (E := E) st.xs.length idxs)).run st =
      pure (idxs.map (fun idx => (st.xs[idx]?).getD 0),
        { st with reps := st.reps ++ idxs.map (AlgRep.unit st.xs.length) }) := by
  induction idxs generalizing st with
  | nil =>
    simp [queryUnitIndices]
  | cons idx rest ih =>
    have hlen : (AlgRep.unit (n := n) st.xs.length idx).betas.length = st.xs.length := by simp
    simp only [queryUnitIndices, simulateQ_bind, StateT.run_bind]
    have hstep :
        (simulateQ (aomdlHandler C) (queryDLog (E := E) (AlgRep.unit st.xs.length idx))).run st =
          pure (some ((st.xs[idx]?).getD 0),
            { st with reps := st.reps ++ [AlgRep.unit st.xs.length idx] }) := by
      simp [queryDLog, aomdlHandler, oracleDLog, hlen, StateT.run_bind,
        StateT.run_get, StateT.run_set, StateT.run_map,
        AlgRep.dlog_unit]
    rw [hstep, pure_bind]
    let st' : InteractiveState n :=
      { st with reps := st.reps ++ [AlgRep.unit st.xs.length idx] }
    have hxs' : st'.xs = st.xs := rfl
    have hih := ih st'
    simp only [hxs'] at hih
    simp only [simulateQ_pure, StateT.run_pure, Option.getD_some]
    rw [hih, pure_bind]
    simp [st', List.append_assoc]

/-- Build the exact list of post-forge unit indices to query on `DLog`
(skipping the single selected `piv` variable). -/
def postForgeUnitIndices (qS : ℕ) (piv : Pivot)
    (slots : List (Option (SessionEq n))) : List ℕ :=
  let inact1 := ((List.range qS).filter fun j =>
    ((slots[j]?).getD none).isNone && decide (piv ≠ .inact1 j)).map fun j => 1 + 2 * j
  let inact2 := ((List.range qS).filter fun j =>
    ((slots[j]?).getD none).isNone && decide (piv ≠ .inact2 j)).map fun j => 2 + 2 * j
  let key0List := if piv = .key0 then [] else [0]
  let actU2 := ((List.range qS).filter fun j =>
    ((slots[j]?).getD none).isSome && decide (piv ≠ .slot j)).map fun j => 2 + 2 * j
  inact1 ++ inact2 ++ key0List ++ actU2

omit [Fact n.Prime] in
private theorem countP_split_one (qS jStar : ℕ) (hjStar : jStar < qS)
    (p : ℕ → Bool) (hpStar : p jStar = true) :
    (List.range qS).countP p =
      ((List.range qS).countP fun j => p j && decide (j ≠ jStar)) + 1 := by
  induction qS with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_append,
      List.countP_cons, List.countP_nil, List.countP_cons, List.countP_nil]
    by_cases hk : k = jStar
    · subst hk
      have hpre :
          ((List.range k).countP fun j => p j && decide (j ≠ k)) =
          (List.range k).countP p := by
        apply List.countP_congr
        intro j hj
        have hne : j ≠ k := Nat.ne_of_lt (List.mem_range.mp hj)
        simp [hne]
      rw [hpre]
      simp [hpStar]
    · have hlt : jStar < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjStar) (Ne.symm hk)
      rw [ih hlt]
      cases p k <;> simp [hk]

omit [Fact n.Prime] in
/-- Total post-forge `DLog` queries equal `2 * qS - m` in all four valid pivot
regimes, bringing total `DLog` queries to `2 * qS < 2 * qS + 1`. -/
theorem postForgeUnitIndices_length (qS : ℕ) (piv : Pivot)
    (slots : List (Option (SessionEq n)))
    (hpiv : piv = .key0 ∨
      (∃ jStar < qS, piv = .slot jStar ∧ ((slots[jStar]?).getD none).isSome = true) ∨
      (∃ jStar < qS, piv = .inact1 jStar ∧ (slots[jStar]?).getD none = none) ∨
      (∃ jStar < qS, piv = .inact2 jStar ∧ (slots[jStar]?).getD none = none)) :
    ((List.range qS).countP fun j => ((slots[j]?).getD none).isSome) +
      (postForgeUnitIndices qS piv slots).length = 2 * qS := by
  have hpart :
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isSome) +
        ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) = qS := by
    have h := List.length_eq_countP_add_countP
      (fun j => ((slots[j]?).getD none).isSome) (l := List.range qS)
    have hnot :
        ((List.range qS).countP fun j => decide ¬((slots[j]?).getD none).isSome = true) =
          ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) := by
      apply List.countP_congr
      intro j _
      cases (slots[j]?).getD none <;> rfl
    rw [List.length_range, hnot] at h
    exact h.symm
  unfold postForgeUnitIndices
  simp only [List.length_append, List.length_map, ← List.countP_eq_length_filter]
  rcases hpiv with rfl | ⟨jStar, hjStar, rfl, hisSomeStar⟩ |
      ⟨jStar, hjStar, rfl, hnoneStar⟩ | ⟨jStar, hjStar, rfl, hnoneStar⟩
  · have hc1 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.key0 ≠ .inact1 j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) :=
      List.countP_congr fun _ _ => by simp
    have hc2 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.key0 ≠ .inact2 j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) :=
      List.countP_congr fun _ _ => by simp
    have hc3 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isSome && decide (Pivot.key0 ≠ .slot j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isSome) :=
      List.countP_congr fun _ _ => by simp
    simp only [↓reduceIte, List.length_nil, hc1, hc2, hc3]
    omega
  · have hc1 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.slot jStar ≠ .inact1 j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) :=
      List.countP_congr fun _ _ => by simp
    have hc2 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.slot jStar ≠ .inact2 j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) :=
      List.countP_congr fun _ _ => by simp
    have hc3 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isSome && decide (Pivot.slot jStar ≠ .slot j)) =
      ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isSome && decide (j ≠ jStar)) := by
      apply List.countP_congr
      intro j _
      have heq : (Pivot.slot jStar ≠ .slot j) ↔ (j ≠ jStar) := by
        constructor
        · intro h h'; exact h (h' ▸ rfl)
        · intro h h'; injection h' with h''; exact h h''.symm
      simp [heq]
    have hsp := countP_split_one qS jStar hjStar
      (fun j => ((slots[j]?).getD none).isSome) hisSomeStar
    have hnk : ¬(Pivot.slot jStar = .key0) := fun h => nomatch h
    simp only [hnk, ↓reduceIte, List.length_singleton, hc1, hc2, hc3]
    omega
  · have hc1 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.inact1 jStar ≠ .inact1 j)) =
      ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (j ≠ jStar)) := by
      apply List.countP_congr
      intro j _
      have heq : (Pivot.inact1 jStar ≠ .inact1 j) ↔ (j ≠ jStar) := by
        constructor
        · intro h h'; exact h (h' ▸ rfl)
        · intro h h'; injection h' with h''; exact h h''.symm
      simp [heq]
    have hc2 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.inact1 jStar ≠ .inact2 j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) :=
      List.countP_congr fun _ _ => by simp
    have hc3 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isSome && decide (Pivot.inact1 jStar ≠ .slot j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isSome) :=
      List.countP_congr fun _ _ => by simp
    have hsp := countP_split_one qS jStar hjStar
      (fun j => ((slots[j]?).getD none).isNone) (by simp [hnoneStar])
    have hnk : ¬(Pivot.inact1 jStar = .key0) := fun h => nomatch h
    simp only [hnk, ↓reduceIte, List.length_singleton, hc1, hc2, hc3]
    omega
  · have hc1 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.inact2 jStar ≠ .inact1 j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isNone) :=
      List.countP_congr fun _ _ => by simp
    have hc2 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (Pivot.inact2 jStar ≠ .inact2 j)) =
      ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isNone && decide (j ≠ jStar)) := by
      apply List.countP_congr
      intro j _
      have heq : (Pivot.inact2 jStar ≠ .inact2 j) ↔ (j ≠ jStar) := by
        constructor
        · intro h h'; exact h (h' ▸ rfl)
        · intro h h'; injection h' with h''; exact h h''.symm
      simp [heq]
    have hc3 : ((List.range qS).countP fun j =>
        ((slots[j]?).getD none).isSome && decide (Pivot.inact2 jStar ≠ .slot j)) =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isSome) :=
      List.countP_congr fun _ _ => by simp
    have hsp := countP_split_one qS jStar hjStar
      (fun j => ((slots[j]?).getD none).isNone) (by simp [hnoneStar])
    have hnk : ¬(Pivot.inact2 jStar = .key0) := fun h => nomatch h
    simp only [hnk, ↓reduceIte, List.length_singleton, hc1, hc2, hc3]
    omega

/-- Top-level zip lookup avoiding nested `let` expansion. -/
def lookupZip (idxs : List ℕ) (vals : List (ZMod n)) (idx : ℕ) : ZMod n :=
  match (List.zip idxs vals).find? (fun p => decide (p.1 = idx)) with
  | some (_, v) => v
  | none => 0

/-- Top-level secret reconstruction from `(idxs, vals)` returned by
`queryUnitIndices`. -/
def reconstructFromQueried (qS : ℕ) (sStar : ZMod n) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n))) (piv : Pivot)
    (idxs : List ℕ) (vals : List (ZMod n)) : List (ZMod n) :=
  let inactiveVals := (List.range qS).map fun j =>
    (lookupZip idxs vals (1 + 2 * j), lookupZip idxs vals (2 + 2 * j))
  let x0Known := lookupZip idxs vals 0
  let u2Known := (List.range qS).map fun j => lookupZip idxs vals (2 + 2 * j)
  reconstructSecrets qS sStar repF slots piv inactiveVals x0Known u2Known

/-- Execute the post-forge unit `DLog` queries and reconstruct the full
challenge secret vector `xs` of length `2 * qS + 1`. -/
def postForgeSolve (qS : ℕ) (sStar : ZMod n) (repF : AlgRep (ZMod n))
    (slots : List (Option (SessionEq n))) :
    OracleComp (AomdlFullSpec n E) (List (ZMod n)) := do
  let vals ← queryUnitIndices (E := E) (2 * qS + 1)
    (postForgeUnitIndices qS (choosePivot qS repF slots) slots)
  pure (reconstructFromQueried qS sStar repF slots (choosePivot qS repF slots)
    (postForgeUnitIndices qS (choosePivot qS repF slots) slots) vals)

private theorem lookupZip_map (l : List ℕ) (f : ℕ → ZMod n) (x : ℕ) (hx : x ∈ l) :
    lookupZip l (l.map f) x = f x := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    unfold lookupZip
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases hax : a = x
    · subst hax; simp
    · simp only [decide_eq_false hax]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (hax rfl).elim
      · exact ih hmem

/-- **Main post-forge extraction theorem**: starting from any non-aborted
`InteractiveState` of width `2 * qS + 1` whose `reps` are well-typed and have
count equal to the number of active `Sign''` slots, if `repF.dlog st.xs = sStar`
and `NonDeg qS repF slots` holds, `postForgeSolve` deterministically wins the
interactive AOMDL game (`interactiveWinsBool p.2 p.1 = true`). -/
theorem postForgeSolve_wins (C : Curve n E X) (qS : ℕ) (sStar : ZMod n)
    (repF : AlgRep (ZMod n)) (slots : List (Option (SessionEq n)))
    (st : InteractiveState n)
    (habort : st.aborted = false)
    (hxs : st.xs.length = 2 * qS + 1)
    (hrepsLen : st.reps.length =
      ((List.range qS).countP fun j => ((slots[j]?).getD none).isSome))
    (hrepsTyped : ∀ r ∈ st.reps, r.betas.length = 2 * qS + 1)
    (hr : repF.betas.length = 2 * qS + 1)
    (hforge : repF.dlog st.xs = sStar)
    (hnd : NonDeg qS repF slots)
    (hactive : ∀ j < qS, ∀ eq, (slots[j]?).getD none = some eq →
      (eq.rep qS j).dlog st.xs = eq.s) :
    ∀ p ∈ support ((simulateQ (aomdlHandler C)
        (postForgeSolve (E := E) qS sStar repF slots)).run st),
      interactiveWinsBool p.2 p.1 = true := by
  intro p hp
  set piv := choosePivot qS repF slots with hpivDef
  set idxs := postForgeUnitIndices qS piv slots with hidxsDef
  have hrun :
      (simulateQ (aomdlHandler C) (postForgeSolve (E := E) qS sStar repF slots)).run st =
        pure (reconstructFromQueried qS sStar repF slots piv idxs
            (idxs.map fun idx => (st.xs[idx]?).getD 0),
          { st with reps := st.reps ++ idxs.map (AlgRep.unit (2 * qS + 1)) }) := by
    unfold postForgeSolve
    rw [← hpivDef, ← hidxsDef, simulateQ_bind, StateT.run_bind]
    have hsim := simulate_queryUnitIndices C (E := E) idxs st
    rw [hxs] at hsim
    rw [hsim, pure_bind, simulateQ_pure, StateT.run_pure]
  rw [hrun, support_pure, Set.mem_singleton_iff] at hp
  subst hp
  have hrec : reconstructFromQueried qS sStar repF slots piv idxs
      (idxs.map fun idx => (st.xs[idx]?).getD 0) = st.xs := by
    unfold reconstructFromQueried
    rw [hpivDef]
    apply reconstructSecrets_eq_xs qS sStar repF slots _ _ _ st.xs hr hxs hforge hnd hactive
    · intro j hj hs hne
      rw [← hpivDef] at hne
      have hmem : 1 + 2 * j ∈ idxs := by
        rw [hidxsDef]; unfold postForgeUnitIndices
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        rw [List.mem_map]
        exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hs, hne]⟩, rfl⟩
      simp [hj, lookupZip_map idxs _ _ hmem]
    · intro j hj hs hne
      rw [← hpivDef] at hne
      have hmem : 2 + 2 * j ∈ idxs := by
        rw [hidxsDef]; unfold postForgeUnitIndices
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        rw [List.mem_map]
        exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hs, hne]⟩, rfl⟩
      simp [hj, lookupZip_map idxs _ _ hmem]
    · intro hne
      rw [← hpivDef] at hne
      have hmem : 0 ∈ idxs := by
        rw [hidxsDef]; unfold postForgeUnitIndices
        apply List.mem_append_left; apply List.mem_append_right
        simp [hne]
      exact lookupZip_map idxs _ _ hmem
    · intro j hj his hne
      rw [← hpivDef] at hne
      have hmem : 2 + 2 * j ∈ idxs := by
        rw [hidxsDef]; unfold postForgeUnitIndices
        apply List.mem_append_right
        rw [List.mem_map]
        exact ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [his, hne]⟩, rfl⟩
      simp [hj, lookupZip_map idxs _ _ hmem]
  have hpivSpec : piv = .key0 ∨
      (∃ jStar < qS, piv = .slot jStar ∧ ((slots[jStar]?).getD none).isSome = true) ∨
      (∃ jStar < qS, piv = .inact1 jStar ∧ (slots[jStar]?).getD none = none) ∨
      (∃ jStar < qS, piv = .inact2 jStar ∧ (slots[jStar]?).getD none = none) := by
    rw [hpivDef]
    rcases choosePivot_spec hnd with ⟨h1, _⟩ | ⟨j, hj, h1, _, his⟩ |
        ⟨j, hj, h1, hn, _⟩ | ⟨j, hj, h1, hn, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨j, hj, h1, his⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, h1, hn⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, h1, hn⟩))
  have hcount := postForgeUnitIndices_length qS piv slots hpivSpec
  simp only [interactiveWinsBool, habort, Bool.not_false, Bool.true_and,
    AOMDL.winsBool_eq_true_iff]
  change Wins st.xs (st.reps ++ idxs.map (AlgRep.unit (2 * qS + 1)))
    (reconstructFromQueried qS sStar repF slots piv idxs
      (idxs.map fun idx => (st.xs[idx]?).getD 0))
  rw [hrec]
  refine ⟨?_, ?_, rfl⟩
  · rw [List.length_append, List.length_map, hrepsLen, hxs, hidxsDef]
    omega
  · intro r hrMem
    rw [hxs]
    rcases List.mem_append.mp hrMem with hrOld | hrNew
    · exact hrepsTyped r hrOld
    · rw [List.mem_map] at hrNew
      obtain ⟨idx, _, rfl⟩ := hrNew
      simp

end Solver

end Taproot.MuSig2EUF.Extraction
