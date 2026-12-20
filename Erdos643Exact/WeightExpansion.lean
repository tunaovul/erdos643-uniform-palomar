module

public import Erdos643Exact.WeightUpper
public import Mathlib.Data.Nat.Choose.Vandermonde

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Expansion of the weights into codegrees, Lemma 12. -/

@[expose] public section

open Finset
namespace Furedi
variable {V : Type*} [DecidableEq V] {X : Finset V} {H : Finset (Finset V)}
    {c k i : ℕ}

lemma weight_sum (hc : 1 ≤ c) (hi : i ≤ k) :
    weight c i = ∑ j ∈ range k, (c-1).choose j * i.choose (j+1) := by
  have h : weight c i = ∑ j ∈ range c, (c-1).choose j * i.choose (j+1) := by
    rw [weight, show c+i-1 = i+(c-1) by omega, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_eq_zero_of_lt (show c-1 < c by omega), mul_zero,
      add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.choose_symm_of_eq_add (n := c-1) (b := j) (by have := mem_range.mp hj; omega),
      Nat.mul_comm]
  rw [h]
  rcases le_total c k with he|he
  · apply sum_subset (range_mono he)
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (show c-1 < j by simp only [mem_range] at hj; omega), zero_mul]
  · symm
    apply sum_subset (range_mono he)
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (show i < j+1 by simp only [mem_range] at hj; omega), mul_zero]

lemma codegree_total (hu : H ⊆ X.powersetCard k) (s : ℕ) :
    (∑ I ∈ X.powersetCard s, (through H I).card) = H.card * k.choose s := by
  have h : (∑ I ∈ X.powersetCard s, (through H I).card) =
      ∑ A ∈ H, ((X.powersetCard s).filter (· ⊆ A)).card :=
    by
      simp_rw [through, card_eq_sum_ones, sum_filter]
      rw [sum_comm]
  rw [h]
  calc
    _ = ∑ _A ∈ H, k.choose s := by
      refine sum_congr rfl fun A ha => ?_
      obtain ⟨sa, ca⟩ := mem_powersetCard.mp (hu ha)
      have e : (X.powersetCard s).filter (· ⊆ A) = A.powersetCard s := by
        ext I
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sa,h.2⟩,h.1⟩⟩
      rw [e, card_powersetCard, ca]
    _ = _ := by simp

lemma codegree_pairs (hu : H ⊆ X.powersetCard k) (s : ℕ) :
    offDiag H (fun A T => (A ∩ T).card.choose s) =
      ∑ I ∈ X.powersetCard s, (through H I).card * ((through H I).card-1) := by
  refine Eq.trans ?_ (pair_count H (X.powersetCard s) (fun A I => I ⊆ A))
  refine sum_congr rfl fun A ha => sum_congr rfl fun T _ => ?_
  have e : ((X.powersetCard s).filter fun I => I ⊆ A ∧ I ⊆ T) = (A ∩ T).powersetCard s := by
    ext I
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h =>
      ⟨⟨h.1.1.trans (mem_powersetCard.mp (hu ha)).1,h.2⟩,h.1⟩⟩
  dsimp only
  rw [e, card_powersetCard]

lemma weight_expansion (hc : 1 ≤ c) (hu : H ⊆ X.powersetCard k) :
    offDiag H (fun A T => weight c (A ∩ T).card) =
    ∑ j ∈ range k, (c-1).choose j * offDiag H (fun A T => (A ∩ T).card.choose (j+1)) := by
  unfold offDiag
  simp_rw [mul_sum]
  rw [sum_comm (s := range k)]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm (s := range k)]
  exact sum_congr rfl fun T _ => weight_sum hc
    ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp (hu ha)).2)

lemma codegree_cauchy (hu : H ⊆ X.powersetCard k) (s : ℕ) :
    (H.card * k.choose s)^2 ≤ X.card.choose s *
      (offDiag H (fun A T => (A ∩ T).card.choose s) + H.card * k.choose s) := by
  rw [codegree_pairs hu, ← codegree_total hu, ← sum_add_distrib, ← card_powersetCard]
  have e : ∀ a : ℕ, a * (a-1) + a = a^2 := by
    intro a
    cases a with
    | zero => decide
    | succ a => rw [Nat.succ_sub_one]; ring
  simp_rw [e]
  exact_mod_cast sq_sum_le_card_mul_sum_sq (f := fun I => (through H I).card)
    (s := X.powersetCard s)

end Furedi
