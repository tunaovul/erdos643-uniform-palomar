module

public import Erdos643Exact.Ge4

/-!
# The maximum size of a family with distinct unions of disjoint pairs

Once one member of a disjoint pair is known, `Furedi.partner_eq` recovers the
other member from the union. This gives the two equalities in each alternative.
-/

@[expose] public section

open Finset Furedi

theorem erdos643_all_n : ∀ t : ℕ, 4 ≤ t → ∀ n : ℕ, 2 * t + 1 ≤ n →
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = t) ∧
      (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H, Disjoint A B → Disjoint C D → A ∪ B = C ∪ D →
        (A = C ∧ B = D) ∨ (A = D ∧ B = C)) ∧ H.card = m}
      ((n - 1).choose (t - 1) + (n - 1) / t) := by
  intro t ht n hn
  have hcard : (univ : Finset (Fin n)).card = n := by simp
  constructor
  · obtain ⟨H, hu, ha, hc⟩ := lower (univ : Finset (Fin n)) (k := t) (by omega) (by omega)
    rw [hcard] at hc
    refine ⟨H, fun e he => (mem_powersetCard.mp (hu he)).2, ?_, hc⟩
    intro A hA B hB C hC D hD hab hcd h
    rcases ha hA hB hC hD hab hcd h with rfl | rfl
    · exact Or.inl ⟨rfl, partner_eq hab hcd h⟩
    · exact Or.inr ⟨rfl, partner_eq hab hcd.symm (h.trans (union_comm _ _))⟩
  · rintro m ⟨H, hu, ha, rfl⟩
    have hsub : H ⊆ (univ : Finset (Fin n)).powersetCard t :=
      fun e he => mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩
    have hadm : Admissible H := by
      intro A B C D hA hB hC hD hab hcd h
      exact (ha A hA B hB C hC D hD hab hcd h).imp And.left And.left
    have h := upper_ge_4 ht (by rwa [hcard]) H hsub hadm
    rwa [hcard, bound] at h
