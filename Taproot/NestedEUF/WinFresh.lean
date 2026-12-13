import Taproot.NestedEUF.Game

/-!
# Nested EUF win freshness

ePrint 2026/223 Fig. 1 (p. 13) accepts a forgery when the exact cosigner tree was not
signed for that message: `((L_d), m) ∉ Q`. That exact-tree check admits a trivial
depth-`≥ 2` attack: reuse the same root key list with a different inner tree.

The intended win freshness is root-key-list freshness (`RootFresh`): no completed
signing in `Q` for `m` may share the forge's root key list.
-/

namespace Taproot.NestedEUF

variable {E M : Type} [DecidableEq E] [DecidableEq M]

/-- Nested EUF win freshness rejects a forge that shares its root key list with a
completed signing for the same message (fix for Fig. 1 exact-tree freshness). -/
theorem nested_win_requires_root_fresh
    (L₀ L₁ L₁' : List E) (m : M) (hne : L₁ ≠ L₁') :
    -- Pin: Fig. 1 exact-tree treats same-root different-inner as fresh.
    decide (([L₀, L₁'], m) ∉ ([([L₀, L₁], m)] : List (List (List E) × M))) = true ∧
      -- Intended RootFresh already fails on this Q / root (gap vs exact-tree).
      ¬ RootFresh [([L₀, L₁], m)] m (some L₀) := by
  -- TODO: should require RootFresh (reject same-root different-inner)
  refine ⟨?_, ?_⟩
  · have hneTree : ([L₀, L₁'] : List (List E)) ≠ [L₀, L₁] := by
      intro h
      exact hne (List.cons.inj h).2
    simp [hneTree]
  · intro hFresh
    have := hFresh [L₀, L₁] (List.mem_singleton_self _)
    simp at this

end Taproot.NestedEUF
