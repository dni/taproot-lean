import Taproot.MuSig2

/-!
# NestedMuSig2 (BIP draft / eprint 2026/223): correctness

Recursive MuSig2: nested subgroups act as single BIP327 participants at their
parent, and the root aggregate is an ordinary BIP340 signature. This file is
**Phase A** only (correctness / robustness), at the same altitude as
`Taproot.MuSig2`. Unforgeability (EUF-CMA / AOMDL) is out of scope.

We model the BIP's *path-local* Session Context with ν = 2 nonces:

* `nonceAgg` / `nonceAggExt` for intermediate nonce binding
* `getSessionValues` building accumulated `b̌` and `č` along the path
* leaf `partialSign` / `partialSigVerify`
* intermediate scalar aggregation and root aggregation via flat MuSig2

Hashes are arbitrary functions; byte encodings and `KeySort` are left out
(participant lists are already the multisets at each level). Root tweaks use
BIP327 `ApplyTweak` only at the root. Intermediate nonce-scaling identities
use `PrimeOrder` (every point has order dividing `n`), as in BIP340 batch
proofs. Theorems assume honest non-infinite external nonce components (same
spirit as flat MuSig2's `hR ≠ 0`).
-/

namespace Taproot.NestedMuSig2

open Curve BIP340 DLC MuSig2

variable {n : ℕ} [Fact n.Prime] {E X M : Type*} [AddCommGroup E] [DecidableEq E] [DecidableEq X]
  (C : Curve n E X)

/-! ## Nonces -/

/-- A BIP327-style aggregate or participant nonce `(R₁, R₂)`. -/
structure AggNonce (E : Type*) where
  R1 : E
  R2 : E

/-- `NonceAgg`: coordinate-wise sum of participant nonces. -/
def nonceAgg (ns : List (AggNonce E)) : AggNonce E :=
  ⟨(ns.map (·.R1)).sum, (ns.map (·.R2)).sum⟩

variable (aggNonceCoef : AggNonce E → X → ZMod n)

/-- `NonceAggExt`: bind an internal aggregate nonce to the node's aggregate key.
For ν = 2, return `(R₁, b·R₂)` with `b = H(aggnonce, x(Q))` (message-independent). -/
def nonceAggExt (out : AggNonce E) (Q : E) : AggNonce E :=
  let b := aggNonceCoef out (C.x Q)
  ⟨out.R1, b.val • out.R2⟩

/-- The intermediate binding factor used by `nonceAggExt`. -/
def nonceAggExtCoef (out : AggNonce E) (Q : E) : ZMod n :=
  aggNonceCoef out (C.x Q)

omit [Fact n.Prime] [DecidableEq E] [DecidableEq X] in
/-- **External nonce projection**: `NonceAggExt(out, Q) = (R₁, b·R₂)`. -/
theorem nonceAggExt_spec (out : AggNonce E) (Q : E) :
    nonceAggExt C aggNonceCoef out Q =
      ⟨out.R1, (nonceAggExtCoef C aggNonceCoef out Q).val • out.R2⟩ :=
  rfl

omit [DecidableEq E] [DecidableEq X] in
/-- Under prime order, `(a*b)·P = a·(b·P)` for the `ZMod n` value encoding. -/
theorem smul_mul_val (hord : PrimeOrder n E) (a b : ZMod n) (P : E) :
    (a * b).val • P = a.val • (b.val • P) := by
  have hP : n • P = 0 := hord P
  have hmod : (a.val * b.val : ℕ) • P = ((a.val * b.val) % n) • P := by
    have := Nat.div_add_mod (a.val * b.val) n
    conv_lhs => rw [← this]
    rw [add_nsmul, mul_nsmul, hP, nsmul_zero, zero_add]
  rw [ZMod.val_mul, ← hmod, mul_nsmul, nsmul_left_comm]

/-! ## Path-local session -/

/-- One aggregation level on a leaf's path: cosigners (excluding the
distinguished self key) and that node's internal aggregate nonce. -/
structure PathLevel (E : Type*) where
  cosigners : List E
  aggnonce : AggNonce E

/-- Session Context: levels from root (head) toward the leaf (last), optional
root tweaks, and the message. -/
structure SessionCtx (n : ℕ) (E : Type*) (M : Type*) where
  levels : List (PathLevel E)
  tweaks : List (ZMod n × Bool)
  m : M

/-- Public values returned by `GetSessionValues`. -/
structure NestedSession (n : ℕ) (E : Type*) where
  ctx : KeyAggCtx n E
  bCheck : ZMod n
  R : E
  c : ZMod n
  cCheck : ZMod n
  aProd : ZMod n

variable (aggCoef : List E → E → ZMod n)
variable (nonceCoef : E → E → X → M → ZMod n) (challenge : X → X → M → ZMod n)

/-- Participant list at a level: distinguished self key followed by cosigners. -/
def levelKeys (self : E) (cosigners : List E) : List E :=
  self :: cosigners

/-- Walk from the leaf toward the root.
`levels_root_first` lists the root level at the head and the leaf level last.
Returns `(as_leaf_to_root, bs_leaf_toward_root, root_untweaked_ctx)`.
`as_leaf_to_root` has one key coefficient per level.
`bs_leaf_toward_root` has one nonce coefficient per level above the leaf level. -/
def climbPath (levels_root_first : List (PathLevel E)) (pk : E) :
    Option (List (ZMod n) × List (ZMod n) × KeyAggCtx n E) :=
  match levels_root_first.reverse with
  | [] => none
  | leaf :: above =>
    let L := levelKeys pk leaf.cosigners
    let a := aggCoef L pk
    match keyAgg aggCoef L with
    | none => none
    | some ctx₀ =>
      let rec go (rest : List (PathLevel E)) (childOut : AggNonce E) (ctx : KeyAggCtx n E)
          (as : List (ZMod n)) (bs : List (ZMod n)) :
          Option (List (ZMod n) × List (ZMod n) × KeyAggCtx n E) :=
        match rest with
        | [] => some (as, bs, ctx)
        | parent :: rest' =>
          let b := nonceAggExtCoef C aggNonceCoef childOut ctx.Q
          let L' := levelKeys ctx.Q parent.cosigners
          let a' := aggCoef L' ctx.Q
          match keyAgg aggCoef L' with
          | none => none
          | some ctx' => go rest' parent.aggnonce ctx' (as ++ [a']) (bs ++ [b])
      go above leaf.aggnonce ctx₀ [a] []

/-- `GetSessionValues`: rebuild path coefficients, apply root tweaks, compute
root `b₀`, effective nonce `R`, challenge `c`, and products `b̌`, `č`. -/
def getSessionValues (sctx : SessionCtx n E M) (pk : E) : Option (NestedSession n E) :=
  match sctx.levels with
  | [] => none
  | root :: _ =>
    -- Section binders are declared `aggNonceCoef` then `aggCoef`.
    match climbPath C aggNonceCoef aggCoef sctx.levels pk with
    | none => none
    | some (as, bs, ctx₀) =>
      match applyTweaks C ctx₀ sctx.tweaks with
      | none => none
      | some ctx =>
        let b0 := nonceCoef root.aggnonce.R1 root.aggnonce.R2 (C.x ctx.Q) sctx.m
        let R' := root.aggnonce.R1 + b0.val • root.aggnonce.R2
        let R := if R' = 0 then C.G else R'
        let aProd := as.prod
        some ⟨ctx, b0 * bs.prod, R, challenge (C.x R) (C.x ctx.Q) sctx.m,
          challenge (C.x R) (C.x ctx.Q) sctx.m * aProd, aProd⟩

/-! ## Signing and partial verification -/

/-- Nested `Sign`: `s = ±(k₁ + b̌·k₂) + č·g·gacc·sk`. -/
def partialSign (sess : NestedSession n E) (sk k₁ k₂ : ZMod n) : ZMod n :=
  let k := k₁ + sess.bCheck * k₂
  (if C.hasEvenY sess.R then k else -k) +
    sess.cCheck * (gOf C sess.ctx * sess.ctx.gacc * sk)

/-- Nested `PartialSigVerifyInternal` for a participant with public nonce
`(R₁,R₂)` and public key `P`: `s·G = ±(R₁ + b̌·R₂) + (č·g·gacc)·P`. -/
def partialSigVerify (sess : NestedSession n E) (pub : AggNonce E) (P : E) (s : ZMod n) :
    Bool :=
  let Re := pub.R1 + sess.bCheck.val • pub.R2
  decide (C.mulG s = (if C.hasEvenY sess.R then Re else -Re) +
    (sess.cCheck * (gOf C sess.ctx * sess.ctx.gacc)).val • P)

/-- Intermediate aggregation: scalar sum only (no tweak term). -/
def partialSigAggIntermediate (ss : List (ZMod n)) : ZMod n :=
  ss.sum

/-- Root aggregation: reuse flat MuSig2 (`Σ sᵢ + e·g·tacc`). -/
def partialSigAggRoot (ctx : KeyAggCtx n E) (R : E) (c : ZMod n) (ss : List (ZMod n)) :
    PreSig n E :=
  ⟨R, ss.sum + c * gOf C ctx * ctx.tacc⟩

omit [DecidableEq X] in
/-- Honest nested partial signatures pass partial verification. -/
theorem partialSigVerify_sign (sess : NestedSession n E) (sk k₁ k₂ : ZMod n) :
    partialSigVerify C sess ⟨C.mulG k₁, C.mulG k₂⟩ (C.mulG sk)
      (partialSign C sess sk k₁ k₂) = true := by
  simp only [partialSigVerify, partialSign, decide_eq_true_eq, C.val_smul_mulG, ← map_add,
    ← map_neg]
  split_ifs <;> rw [← map_add] <;> congr 1 <;> ring

/-! ## Flat bridge (Λ = 1) -/

/-- A flat (BIP327) session context: one level, given cosigners and root aggnonce. -/
def flatSessionCtx (cosigners : List E) (aggnonce : AggNonce E)
    (tweaks : List (ZMod n × Bool)) (m : M) : SessionCtx n E M :=
  ⟨[⟨cosigners, aggnonce⟩], tweaks, m⟩

omit [DecidableEq X] in
/-- **Flat bridge**: with `Λ = 1`, `getSessionValues` recovers the flat MuSig2
session nonce coefficient, effective nonce, and challenge; `č = c·a` and
`b̌ = b`. -/
theorem getSessionValues_flat (pk : E) (cosigners : List E) (aggnonce : AggNonce E)
    (tweaks : List (ZMod n × Bool)) (m : M) {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef (levelKeys pk cosigners) = some ctx₀)
    (htw : applyTweaks C ctx₀ tweaks = some ctx)
    {sess : NestedSession n E}
    (hs : getSessionValues C aggNonceCoef aggCoef nonceCoef challenge
      (flatSessionCtx cosigners aggnonce tweaks m) pk = some sess) :
    let b := nonceCoef aggnonce.R1 aggnonce.R2 (C.x ctx.Q) m
    let R' := aggnonce.R1 + b.val • aggnonce.R2
    let R := if R' = 0 then C.G else R'
    let a := aggCoef (pk :: cosigners) pk
    let e := challenge (C.x R) (C.x ctx.Q) m
    sess.ctx = ctx ∧ sess.bCheck = b ∧ sess.R = R ∧ sess.c = e ∧
      sess.cCheck = e * a ∧ sess.aProd = a := by
  have h₀' : keyAgg aggCoef (pk :: cosigners) = some ctx₀ := by
    simpa [levelKeys] using h₀
  -- No type ascription: `simpa using` assigns the metavariable to the simplified
  -- form of `hs` (avoids `let`/`Decidable` mismatch and flexible-`simp` on `hs`).
  have hs' := by
    simpa [getSessionValues, flatSessionCtx, climbPath, levelKeys, List.reverse_cons,
      List.reverse_nil, List.nil_append, h₀', htw, climbPath.go] using hs
  subst hs'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Path key-aggregation invariant -/

omit [DecidableEq X] in
/-- **Path invariant (Λ = 1, no tweaks)**: a lone signer aggregates to
`Q = a·sk·G` with `aProd = a`. -/
theorem keyAgg_path_invariant (sk : ZMod n) (out : AggNonce E) (m : M)
    {sess : NestedSession n E}
    (hs : getSessionValues C aggNonceCoef aggCoef nonceCoef challenge
      (flatSessionCtx [] out [] m) (C.mulG sk) = some sess) :
    sess.ctx.gacc = 1 ∧ sess.ctx.tacc = 0 ∧
      sess.aProd = aggCoef [C.mulG sk] (C.mulG sk) ∧
      sess.ctx.Q = C.mulG (sess.aProd * sk) := by
  set P := C.mulG sk
  set a := aggCoef [P] P
  set Q := a.val • P
  have hQdef : (List.map (fun R ↦ (aggCoef [P] R).val • R) [P]).sum = Q := by
    simp [Q, a, List.sum_cons, List.sum_nil]
  have h₀ : keyAgg aggCoef (levelKeys P []) = some ⟨Q, 1, 0⟩ := by
    unfold keyAgg levelKeys
    dsimp
    rw [hQdef]
    split_ifs with hQ0
    · -- Contradicts a successful `getSessionValues`.
      have : (aggCoef [P] P).val • P = 0 := hQ0
      simp [getSessionValues, flatSessionCtx, climbPath, levelKeys,
        List.reverse_cons, List.reverse_nil, List.nil_append, keyAgg,
        this] at hs
    · rfl
  have htw : applyTweaks C ⟨Q, 1, 0⟩ [] = some ⟨Q, 1, 0⟩ := rfl
  have hflat := getSessionValues_flat (C := C) (aggNonceCoef := aggNonceCoef)
    (aggCoef := aggCoef) (nonceCoef := nonceCoef) (challenge := challenge)
    P [] out [] m h₀ htw hs
  obtain ⟨hctx, -, -, -, -, ha⟩ := hflat
  refine ⟨?_, ?_, ha, ?_⟩
  · simp [hctx]
  · simp [hctx]
  · rw [hctx, ha]
    simp [Q, a, P, C.val_smul_mulG]

/-! ## Intermediate aggregation glue -/

omit [DecidableEq E] in
theorem list_sum_map_neg_nested {α : Type*} (l : List α) (f : α → E) :
    (l.map fun x => -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih, add_comm]

/-- Child contribution: public key, public nonce, key-agg coefficient at the
nested node, and partial signature. -/
abbrev ChildPart (E : Type*) := E × AggNonce E × ZMod n × ZMod n

omit [DecidableEq X] in
/-- **Intermediate glue**: if every child verifies under the child session
(`b̌ = b₀·b₁`, `č = č_parent·aᵢ`), then the scalar sum verifies at the parent
with the node's external nonce and `Q₁ = Σ aᵢ·Pᵢ`. -/
theorem partialSigVerify_intermediate (hord : PrimeOrder n E)
    (sessParent : NestedSession n E) (b1 : ZMod n)
    (children : List (ChildPart E))
    (hR : ∀ x ∈ children,
      partialSigVerify C
        { sessParent with
          bCheck := sessParent.bCheck * b1
          cCheck := sessParent.cCheck * x.2.2.1 }
        x.2.1 x.1 x.2.2.2 = true) :
    partialSigVerify C sessParent
      ⟨(children.map fun x => x.2.1.R1).sum,
        b1.val • (children.map fun x => x.2.1.R2).sum⟩
      ((children.map fun x => x.2.2.1.val • x.1).sum)
      (partialSigAggIntermediate (children.map (·.2.2.2))) = true := by
  simp only [partialSigVerify, partialSigAggIntermediate, decide_eq_true_eq]
  have hpart : ∀ x ∈ children,
      C.mulG x.2.2.2 =
        (if C.hasEvenY sessParent.R then
          x.2.1.R1 + (sessParent.bCheck * b1).val • x.2.1.R2
        else
          -(x.2.1.R1 + (sessParent.bCheck * b1).val • x.2.1.R2)) +
        (sessParent.cCheck * x.2.2.1 *
          (gOf C sessParent.ctx * sessParent.ctx.gacc)).val • x.1 := by
    intro x hx
    simpa [partialSigVerify, decide_eq_true_eq, mul_assoc] using hR x hx
  set g' := gOf C sessParent.ctx * sessParent.ctx.gacc
  have step : ∀ x : ChildPart E,
      (sessParent.cCheck * x.2.2.1 * g').val • x.1 =
        (sessParent.cCheck * g').val • (x.2.2.1.val • x.1) := by
    intro x
    have hmul : sessParent.cCheck * x.2.2.1 * g' = (sessParent.cCheck * g') * x.2.2.1 := by
      ring
    rw [hmul]
    exact smul_mul_val hord (sessParent.cCheck * g') x.2.2.1 x.1
  have hpk :
      (children.map fun x => (sessParent.cCheck * x.2.2.1 * g').val • x.1).sum =
        (sessParent.cCheck * g').val •
          (children.map fun x => x.2.2.1.val • x.1).sum := by
    have hmap := List.map_congr_left (l := children) fun x _ => step x
    rw [hmap, List.smul_sum, List.map_map]
    rfl
  have hb_map :
      (children.map fun x => (sessParent.bCheck * b1).val • x.2.1.R2).sum =
        (children.map fun x => sessParent.bCheck.val • (b1.val • x.2.1.R2)).sum := by
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    exact smul_mul_val hord sessParent.bCheck b1 x.2.1.R2
  have hsum : C.mulG (children.map (·.2.2.2)).sum =
      (if C.hasEvenY sessParent.R then
        (children.map fun x => x.2.1.R1).sum +
          sessParent.bCheck.val • (b1.val • (children.map fun x => x.2.1.R2).sum)
      else
        -((children.map fun x => x.2.1.R1).sum +
          sessParent.bCheck.val • (b1.val • (children.map fun x => x.2.1.R2).sum))) +
        (sessParent.cCheck * g').val •
          (children.map fun x => x.2.2.1.val • x.1).sum := by
    rw [map_list_sum, List.map_map]
    have e1 :
        (children.map (⇑C.mulG ∘ fun x : ChildPart E => x.2.2.2)) =
          children.map fun x =>
            (if C.hasEvenY sessParent.R then
              x.2.1.R1 + (sessParent.bCheck * b1).val • x.2.1.R2
            else
              -(x.2.1.R1 + (sessParent.bCheck * b1).val • x.2.1.R2)) +
            (sessParent.cCheck * x.2.2.1 * g').val • x.1 :=
      List.map_congr_left fun x hx => by simpa [g'] using hpart x hx
    rw [e1, List.sum_map_add, hpk]
    congr 1
    split_ifs
    · simp [List.sum_map_add, List.smul_sum, List.map_map, Function.comp_def, hb_map]
    · simp [list_sum_map_neg_nested, List.sum_map_add, List.smul_sum, List.map_map,
        Function.comp_def, hb_map]
  simpa [g'] using hsum

/-! ## Root aggregation soundness -/

/-- A root-level participant: secret witness, public key, public nonce, partial
signature. -/
abbrev RootPart (n : ℕ) (E : Type*) := ZMod n × E × AggNonce E × ZMod n

/-- Convert a nested root participant into a flat MuSig2 `Part`. -/
def toFlatPart (p : RootPart n E) : Part n E :=
  (p.1, ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩, p.2.2.2)

/-- **Root aggregation soundness**: checked root-level partials aggregate to a
valid BIP340 signature, by reduction to `MuSig2.verify_aggregate`. -/
theorem verify_aggregate (parts : List (RootPart n E))
    (hP : ∀ x ∈ parts, x.2.1 = C.mulG x.1)
    (tweaks : List (ZMod n × Bool)) {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef (parts.map (·.2.1)) = some ctx₀)
    (h : applyTweaks C ctx₀ tweaks = some ctx) (m : M)
    (hR : MuSig2.aggNonce (parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩)
      (MuSig2.session C nonceCoef challenge ctx
        (parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩) 0 m).b 0 ≠ 0)
    (hpart : ∀ x ∈ parts,
      let pubs := parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩
      let sess := MuSig2.session C nonceCoef challenge ctx pubs 0 m
      MuSig2.partialSigVerify C aggCoef ctx (parts.map (·.2.1)) sess
        ⟨x.2.1, x.2.2.1.R1, x.2.2.1.R2⟩ x.2.2.2 = true) :
    let pubs := parts.map fun p => ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩
    let sess := MuSig2.session C nonceCoef challenge ctx pubs 0 m
    let sig := MuSig2.partialSigAgg C ctx sess (parts.map (·.2.2.2))
    verify C challenge (C.x ctx.Q) m (C.x sig.R, sig.s) = true := by
  intro pubs sess sig
  let flatParts : List (Part n E) := parts.map toFlatPart
  have hP' : ∀ x ∈ flatParts, x.2.1.P = C.mulG x.1 := by
    intro x hx
    simp only [flatParts, toFlatPart, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hP p hp
  have hkeys : (flatParts.map (·.1)).map C.mulG = parts.map (·.2.1) := by
    simp only [flatParts, toFlatPart, List.map_map, Function.comp_def]
    exact List.map_congr_left fun p hp => (hP p hp).symm
  have h₀' : keyAgg aggCoef ((flatParts.map (·.1)).map C.mulG) = some ctx₀ := by
    simpa [hkeys] using h₀
  have hsnd : flatParts.map (·.2.1) = pubs := by
    simp [flatParts, toFlatPart, pubs]
  have hthd : flatParts.map (·.2.2) = parts.map (·.2.2.2) := by
    simp [flatParts, toFlatPart]
  have hpart_flat : ∀ x ∈ flatParts,
      MuSig2.partialSigVerify C aggCoef ctx ((flatParts.map (·.1)).map C.mulG)
        (MuSig2.session C nonceCoef challenge ctx (flatParts.map (·.2.1)) 0 m) x.2.1 x.2.2
        = true := by
    intro x hx
    simp only [flatParts, toFlatPart, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    dsimp [toFlatPart]
    have hpart' := hpart p hp
    -- Unfold the `let`s in `hpart` so the session/pubkey lists are concrete.
    change MuSig2.partialSigVerify C aggCoef ctx (parts.map (·.2.1))
        (MuSig2.session C nonceCoef challenge ctx
          (parts.map fun q => ⟨q.2.1, q.2.2.1.R1, q.2.2.1.R2⟩) 0 m)
        ⟨p.2.1, p.2.2.1.R1, p.2.2.1.R2⟩ p.2.2.2 = true at hpart'
    have hpub :
        (parts.map fun q => (⟨q.2.1, q.2.2.1.R1, q.2.2.1.R2⟩ : PubSigner E)) =
          flatParts.map (·.2.1) := hsnd.symm
    simp only [hkeys.symm, hpub] at hpart'
    exact hpart'
  have := MuSig2.verify_aggregate C aggCoef nonceCoef challenge flatParts hP' tweaks h₀' h
    (map_zero C.mulG) m (by rw [hsnd]; exact hR) hpart_flat
  rw [hsnd, hthd, MuSig2.adapt_zero] at this
  exact this

/-- **Honest root (flat Λ = 1)**: honest flat MuSig2 signers verify after
aggregation (Nested collapses to BIP327). -/
theorem verify_honest (secs : List (SecSigner n)) (tweaks : List (ZMod n × Bool))
    {ctx₀ ctx : KeyAggCtx n E}
    (h₀ : keyAgg aggCoef (secs.map fun s => C.mulG s.sk) = some ctx₀)
    (h : applyTweaks C ctx₀ tweaks = some ctx) (m : M)
    (hR : MuSig2.aggNonce (secs.map (SecSigner.pub C))
      (MuSig2.session C nonceCoef challenge ctx (secs.map (SecSigner.pub C)) 0 m).b 0 ≠ 0) :
    let sess := MuSig2.session C nonceCoef challenge ctx (secs.map (SecSigner.pub C)) 0 m
    let psigs := secs.map (MuSig2.partialSign C aggCoef ctx (secs.map fun s => C.mulG s.sk) sess)
    let sig := MuSig2.partialSigAgg C ctx sess psigs
    verify C challenge (C.x ctx.Q) m (C.x sig.R, sig.s) = true :=
  MuSig2.verify_honest C aggCoef nonceCoef challenge secs tweaks h₀ h m hR

end Taproot.NestedMuSig2
