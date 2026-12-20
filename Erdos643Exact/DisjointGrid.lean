module

public import Erdos643Exact.FiveMean

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Only disjoint row pairs support the marked count. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {J : ℝ}

def score (J P W : ℝ) := P/W - J/2*(P/(W*W))

lemma pairs_all (X : Finset V) (b : ℕ) :
    (pairs (X.powersetCard b)).card = X.card.choose b * (X.card-b).choose b := by
  have h (A : Finset V) (ha : A ∈ X.powersetCard b) :
      ((X.powersetCard b).filter (Disjoint A)).card = (X.card-b).choose b := by
    have e : (X.powersetCard b).filter (Disjoint A) = (X \ A).powersetCard b := by
      ext B
      simp only [mem_filter,mem_powersetCard,subset_sdiff,disjoint_comm (a := A)]
      tauto
    rw [e,card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp ha).1,
      (mem_powersetCard.mp ha).2]
  rw [pairs,card_eq_sum_ones,sum_filter,sum_product]
  simp_rw [← sum_filter,← card_eq_sum_ones]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,card_powersetCard]

lemma mass_grid (hj : 0 < J) :
    massSum X k F W ≤ ((X.card.choose (k-2):ℝ)*(X.card-(k-2)).choose (k-2))/J +
      J/4 * ∑ r ∈ grid X k, (∑ w ∈ X, ∑ y ∈ X, mark X k F W r w y)^2 := by
  let f := fun r => ∑ w ∈ X, ∑ y ∈ X, mark X k F W r w y
  have eq : ∑ r ∈ grid X k, (if Disjoint r.1 r.2 then 1/J else 0) =
      ((X.card.choose (k-2):ℝ)*(X.card-(k-2)).choose (k-2))/J := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((pairs (X.powersetCard (k-2))).card:ℝ) * _ = _
    rw [pairs_all,Nat.cast_mul,mul_one_div]
  rw [← eq,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  change f r ≤ _ + J/4 * f r ^ 2
  split
  · apply le_of_mul_le_mul_left _ hj
    rw [mul_add,mul_one_div_cancel hj.ne']
    linarith only [sq_nonneg (2-J*f r)]
  rename_i h
  have e : f r = 0 := by
    apply sum_eq_zero
    intro w _
    apply sum_eq_zero
    intro y _
    rw [mark,ite_eq_right (by intro hr; exact h (mem_filter.mp hr).2)]
  simp [e]

end Weighted
end Furedi.Small
