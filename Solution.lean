module

public import Erdos643Exact

/-!
# Distinct unions of disjoint pairs (Erdős #643)

The bridge combines the construction in `Furedi.lower` with `Furedi.upper_ge_4`.
-/

public section

namespace Erdos643

theorem exact_formula : ∀ t : ℕ, 4 ≤ t → ∀ n : ℕ, 2 * t + 1 ≤ n →
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) ∧
      (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H, Disjoint A B → Disjoint C D → A ∪ B = C ∪ D →
        (A = C ∧ B = D) ∨ (A = D ∧ B = C)) ∧ H.card = m}
      ((n - 1).choose (t - 1) + (n - 1) / t) :=
  erdos643_all_n

end Erdos643
