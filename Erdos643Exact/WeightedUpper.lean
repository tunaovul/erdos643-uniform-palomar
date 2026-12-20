module

public import Erdos643Exact.Weighted

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The second moment in terms of the joint cost bound. -/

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

lemma mark_diag (hk : 4 ≤ k) (hf : Admissible F) (hs : Valid X k F W a t) (t : Rows V) :
    (∑ x ∈ X, ∑ y ∈ X, mark X k F W t x y)^2 +
      2*(∑ x ∈ X, ∑ y ∈ X, mark X k F W t x y * mark X k F W t x y) ≤
      4 * ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, mark X k F W t x y * mark X k F W t x z := by
  apply with_diagonal
  · intro x y
    unfold mark
    split
    · exact inv_nonneg.mpr (hs.pos ..).le
    · exact le_rfl
  · intro x y
    rw [mark,mark,col_comm X k F x y,hs.comm x y]
  intro x y u v a b
  have h : ∀ i j, mark X k F W t i j ≠ 0 →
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

lemma joint_diag_sum (hs : Valid X k F W a t) {Y : ℝ} (hY : 0 ≤ Y)
    (hle : ∀ y z, y ≠ z → (∑ w ∈ X, joint X k F W w y z) ≤ Y) :
    (∑ y ∈ X, ((4 * ∑ z ∈ X, ∑ w ∈ X, joint X k F W w y z) -
    2*(∑ w ∈ X, joint X k F W w y y))) ≤ (2+4*Y) * (X.card:ℝ)^2 := by
  rw [show (2+4*Y)*(X.card:ℝ)^2 = X.card • ((2+4*Y)*(X.card:ℝ)) by rw [nsmul_eq_mul]; ring]
  apply sum_le_card_nsmul
  intro y hy
  rw [← add_sum_erase _ _ hy]
  have h₁ := sum_le_card_nsmul X _ 1 fun w _ => joint_one hs w y y
  have h₂ := sum_le_card_nsmul (X.erase y) _ _ fun z hz =>
    hle y z (Ne.symm (mem_erase.mp hz).1)
  rw [nsmul_eq_mul] at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (erase_subset y X))) hY]

lemma sharp_upper (hk : 4 ≤ k) (hf : Admissible F) (hs : Valid X k F W a t) {Y : ℝ} (hY : 0 ≤ Y)
    (hle : ∀ y z, y ≠ z → (∑ w ∈ X, joint X k F W w y z) ≤ Y) :
    (massSum X k F W)^2 ≤ (X.card.choose (k-2) : ℝ)^2 * ((2+4*Y) * (X.card:ℝ)^2) := by
  have h := joint_diag_sum hs hY hle
  let f := mark X k F W
  unfold massSum
  apply le_trans (sq_sum_le_card_mul_sum_sq ..)
  rw [show (grid X k).card = (X.card.choose (k-2))^2 by
    simp [grid,sq],Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := sum_le_sum (s := grid X k) fun t _ => mark_diag hk hf hs t
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have e : (∑ t ∈ grid X k, ∑ w ∈ X, ∑ y ∈ X, ∑ z ∈ X, f t w y * f t w z) =
      ∑ y ∈ X, ∑ z ∈ X, ∑ w ∈ X, joint X k F W w y z := by
    rw [sum_comm]
    have e' : ∀ w, (∑ t ∈ grid X k, ∑ y ∈ X, ∑ z ∈ X, f t w y * f t w z) =
        ∑ y ∈ X, ∑ z ∈ X, joint X k F W w y z := by
      intro w
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_comm
    simp_rw [e']
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  have e' : (∑ t ∈ grid X k, ∑ w ∈ X, ∑ y ∈ X, f t w y * f t w y) =
      ∑ y ∈ X, ∑ w ∈ X, joint X k F W w y y := by
    rw [sum_comm,sum_comm (s := X) (f := fun y w => joint X k F W w y y)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← e,← e'] at h
  unfold f at h
  exact (le_sub_iff_add_le.mpr ht).trans h

end Weighted
end Furedi.Small

