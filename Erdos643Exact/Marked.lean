module

public import Erdos643Exact.ColumnScale

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The weight of a common column on a disjoint row pair. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

def mark (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) (t : Rows V) (w y : V) :=
  if t ∈ pairs (col X k F w y) then (denom s (col X k F w y) : ℝ)⁻¹ else 0

lemma mark_sq (hk : 4 ≤ k) (hf : Admissible F) (hs : 0 < s) (X : Finset V) (t : Rows V) :
    (∑ x ∈ X, ∑ y ∈ X, mark X k F s t x y)^2 ≤
      4 * ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, mark X k F s t x y * mark X k F s t x z := by
  apply intersect_square
  · intro x y
    unfold mark
    split
    · exact inv_nonneg.mpr (denom_pos hs _).le
    · exact le_rfl
  · intro x y
    rw [mark,mark,col_comm X k F x y]
  intro x y u v a b
  have h : ∀ i j, mark X k F s t i j ≠ 0 →
      t.1 ∈ col X k F i j ∧ t.2 ∈ col X k F i j ∧ Disjoint t.1 t.2 := by
    intro i j e
    unfold mark at e
    split at e
    · rename_i ht
      exact ⟨(mem_product.mp (mem_filter.mp ht).1).1,(mem_product.mp (mem_filter.mp ht).1).2,
        (mem_filter.mp ht).2⟩
    contradiction
  obtain ⟨a₁,a₂,d⟩ := h x y a
  obtain ⟨b₁,b₂,_⟩ := h u v b
  have c := (mem_powersetCard.mp (mem_filter.mp a₁).1).2
  exact hf.common_completions (card_pos.mp (by omega)) (insert_nonempty ..) d
    (disjoint_union_right.mpr ⟨(col_union a₁).1,(col_union a₂).1⟩)
    (disjoint_union_right.mpr ⟨(col_union b₁).1,(col_union b₂).1⟩)
    (col_union a₁).2 (col_union a₂).2 (col_union b₁).2 (col_union b₂).2

lemma total_mark (X : Finset V) (F : Finset (Finset V)) (k : ℕ) (s : ℝ) (w y : V) :
    (∑ t ∈ grid X k, mark X k F s t w y) =
      ((pairs (col X k F w y)).card : ℝ) / (denom s (col X k F w y)) := by
  unfold mark
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (grid_sub ..),sum_const,
    nsmul_eq_mul,div_eq_mul_inv]

def joint (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) (w y z : V) :=
  ∑ t ∈ grid X k, mark X k F s t w y * mark X k F s t w z

lemma joint_eq (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) (w y z : V) :
    joint X k F s w y z =
    ((pairs (col X k F w y ∩ col X k F w z)).card : ℝ) /
      ((denom s (col X k F w y))*(denom s (col X k F w z))) := by
  have e : (grid X k).filter (fun t =>
      t ∈ pairs (col X k F w y) ∧ t ∈ pairs (col X k F w z)) =
      pairs (col X k F w y ∩ col X k F w z) := by
    ext t
    rw [mem_filter,and_iff_right_of_imp (fun h => grid_sub _ _ _ _ _ h.1)]
    simp only [pairs,mem_filter,mem_product,mem_inter]
    tauto
  unfold joint mark
  simp_rw [ite_mul,zero_mul,mul_ite_zero,← ite_and]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_inv]


lemma joint_one (hs : 0 < s) (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (w y z : V) :
    joint X k F s w y z ≤ 1 := by
  rw [joint_eq,div_le_iff₀ (mul_pos (denom_pos hs _) (denom_pos hs _)),one_mul]
  have h := card_le_card (show pairs (col X k F w y ∩ col X k F w z) ⊆
      col X k F w y ×ˢ col X k F w z from
    (filter_subset ..).trans (product_subset_product inter_subset_left inter_subset_right))
  rw [card_product] at h
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (le_max_left ..) (le_max_left ..) (Nat.cast_nonneg _) (denom_pos hs _).le

def massSum (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) :=
  ∑ t ∈ grid X k, ∑ w ∈ X, ∑ y ∈ X, mark X k F s t w y

end Furedi.Small
