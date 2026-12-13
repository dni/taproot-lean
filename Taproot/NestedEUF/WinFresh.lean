import Taproot.NestedEUF.Game

/-!
# Nested EUF win freshness

ePrint 2026/223 Fig. 1 (p. 13) accepts a forgery when the exact cosigner tree was not
signed for that message: `((L_d), m) ∉ Q`. That exact-tree check admits a trivial
depth-`≥ 2` attack: reuse the same root key list with a different inner tree.

The intended win freshness is root-key-list freshness (`RootFresh`). No completed
signing in `Q` for `m` may share the forge's root key list.
-/

namespace Taproot.NestedEUF

open Curve

variable {E M : Type} [DecidableEq E] [DecidableEq M]

/-- Nested EUF win freshness rejects a forge that shares its root key list with a
completed signing for the same message (fix for Fig. 1 exact-tree freshness). -/
theorem nested_win_requires_root_fresh
    (L₀ L₁ L₁' : List E) (m : M) (_hne : L₁ ≠ L₁') :
    -- Fix: root-key-list freshness rejects same-root different-inner.
    decide (∀ p ∈ ([([L₀, L₁], m)] : List (List (List E) × M)),
        p.2 = m → p.1.head? ≠ some L₀) = false ∧
      ¬ RootFresh [([L₀, L₁], m)] m (some L₀) := by
  refine ⟨?_, ?_⟩
  · simp
  · intro hFresh
    have := hFresh [L₀, L₁] (List.mem_singleton_self _)
    simp at this

variable {n : ℕ} [Fact n.Prime] {X : Type} [AddCommGroup E]
  [DecidableEq X] (C : Curve n E X)

/-- Same-root different-inner forgeries fail the executable Nested EUF win check. -/
theorem nestedWinBool_rejects_same_root
    (challenge : X → X → M → ZMod n) (aggCoef : List E → E → ZMod n)
    (pk1 : E) (L₀ L₁ L₁' : List E) (R : E) (m : M) (s : ZMod n)
    (_hne : L₁ ≠ L₁') :
    nestedWinBool C challenge aggCoef pk1 [([L₀, L₁], m)]
      ⟨[L₀, L₁'], R, m, s⟩ = false := by
  have hNotFresh : ¬ RootFresh [([L₀, L₁], m)] m (some L₀) := by
    intro hFresh
    have := hFresh [L₀, L₁] (List.mem_singleton_self _)
    simp at this
  cases hwin : nestedWinBool C challenge aggCoef pk1 [([L₀, L₁], m)]
      ⟨[L₀, L₁'], R, m, s⟩ with
  | false => rfl
  | true =>
    have hRF := RootFresh_of_nestedWinBool C challenge aggCoef pk1 _ _ hwin
    simp only [List.head?_cons] at hRF
    exact (hNotFresh hRF).elim

end Taproot.NestedEUF
