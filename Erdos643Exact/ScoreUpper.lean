module

public import Erdos643Exact.DisjointGrid

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Upper bound on the diagonal-adjusted total of column scores. -/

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

variable {J Y : ℝ}

lemma joint_retain (hle : ∀ y z, y ≠ z → (∑ w ∈ X, joint X k F W w y z) ≤ Y) :
    (∑ y ∈ X, ∑ z ∈ X, ∑ w ∈ X, joint X k F W w y z) ≤
      (∑ y ∈ X, ∑ w ∈ X, joint X k F W w y y) + (X.card:ℝ)*((X.card-1:ℕ):ℝ)*Y := by
  rw [mul_assoc,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  rw [← add_sum_erase _ _ hy]
  apply add_le_add le_rfl
  have h := sum_le_card_nsmul (X.erase y) _ _ fun z hz =>
    hle y z (Ne.symm (mem_erase.mp hz).1)
  rwa [nsmul_eq_mul,card_erase_of_mem hy] at h

lemma score_upper (hk : 4 ≤ k) (hf : Admissible F) (hs : Valid X k F W a t) (hj : 0 < J)
    (hle : ∀ y z, y ≠ z → (∑ w ∈ X, joint X k F W w y z) ≤ Y) :
    (∑ w ∈ X, ∑ y ∈ X, score J (pairs (col X k F w y)).card (W w y)) ≤
      ((X.card.choose (k-2):ℝ)*(X.card-(k-2)).choose (k-2))/J +
      J*((X.card:ℝ)*((X.card-1:ℕ):ℝ)*Y) := by
  have h := joint_retain hle
  let f := mark X k F W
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
  rw [← e,← e'] at h
  unfold f at h
  have ee : (∑ y ∈ X, ∑ w ∈ X, joint X k F W w y y) =
      (∑ w ∈ X, ∑ y ∈ X, ((pairs (col X k F w y)).card:ℝ) / (W w y*W w y)) := by
    rw [sum_comm]
    simp only [joint_eq,inter_self]
  have h₁ := mass_grid (k := k) (X := X) (F := F) (W := W) hj
  unfold massSum at h₁
  simp only [score,sum_sub_distrib,← mul_sum]
  rw [← ee,← e']
  unfold f
  simp_rw [← total_mark]
  rw [sum_comm]
  have v (y : V) : (∑ w ∈ X, ∑ t ∈ grid X k, mark X k F W t w y) =
      ∑ t ∈ grid X k, ∑ w ∈ X, mark X k F W t w y := sum_comm
  simp_rw [v]
  rw [sum_comm (s := X) (t := grid X k)]
  have u (t) : (∑ y ∈ X, ∑ w ∈ X, mark X k F W t w y) =
      ∑ w ∈ X, ∑ y ∈ X, mark X k F W t w y := sum_comm
  simp_rw [u]
  linarith only [h₁,mul_le_mul_of_nonneg_left ht hj.le,mul_le_mul_of_nonneg_left h hj.le]

end Weighted
end Furedi.Small
