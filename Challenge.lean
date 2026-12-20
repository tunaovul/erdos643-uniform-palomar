module

public import Mathlib

/-!
# Distinct unions of disjoint pairs (Erdős #643)

For every `t ≥ 4` and every `n ≥ 2t + 1`, determine the largest size of a family
of `t`-element subsets of `Fin n` in which each union of two disjoint members
determines the pair up to order. Natural number division gives the floor.
-/

@[expose] public section

namespace Erdos643

theorem exact_formula : ∀ t : ℕ, 4 ≤ t → ∀ n : ℕ, 2 * t + 1 ≤ n →
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) ∧
      (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H, Disjoint A B → Disjoint C D → A ∪ B = C ∪ D →
        (A = C ∧ B = D) ∨ (A = D ∧ B = C)) ∧ H.card = m}
      ((n - 1).choose (t - 1) + (n - 1) / t) := by
  sorry

end Erdos643
