module

public import Erdos643Exact.TailParameters

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Continue the spectral argument up to the start of the column range. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma product_bound (hk : 10 ≤ k) (ht : k < 32)
    (hn : longEnd k < n) (hr : n ≤ limit k) :
    100*(n:ℝ)^2*S n k ≤ 96*(k:ℝ)^2*J k*G n k := by
  obtain ⟨hv,hk',_⟩ := long_space hk hn
  have h := G_fraction (show 3 ≤ k by omega) (show 2*k+1 ≤ n by omega)
    (show 30*(k-1) ≤ n-k-1 by omega)
  norm_num at h
  have hg := G_pos (show 3 ≤ k by omega) (show 2*k+1 ≤ n by omega)
  have hj := J_pos (show 1 ≤ k by omega)
  have hs := S_pos (show k ≤ n by omega)
  have hj' : 0 ≤ (k:ℝ)^2*J k := by positivity
  rcases lt_or_ge n (14*k^2+1) with e|e
  · have l := (limit_bounds hk ht (n := 2*n) (by
      have h : 28*k^2 ≤ limit k := (tail_table hk ht).1
      omega)).1
    push_cast at l
    have d := D_delete (show 2 ≤ k by omega) (show k+1 ≤ n by omega) (a := 3)
      ((Nat.mul_le_mul_left (3*k) (Nat.sub_le k 1)).trans (by rw [mul_assoc,← pow_two]; exact hv))
    norm_num at d
    linarith only [mul_le_mul_of_nonneg_right l hs.le,mul_le_mul_of_nonneg_left d hj',
      mul_le_mul_of_nonneg_left h hj',mul_nonneg hj' hg.le]
  · have d := D_delete (show 2 ≤ k by omega) (show k+1 ≤ n by omega) (a := 14)
      ((Nat.mul_le_mul_left (14*k) (Nat.sub_le k 1)).trans (by rw [mul_assoc,← pow_two]; omega))
    norm_num at d
    linarith only [mul_le_mul_of_nonneg_right (limit_bounds hk ht hr).1 hs.le,
      mul_le_mul_of_nonneg_left d hj',mul_le_mul_of_nonneg_left h hj',mul_nonneg hj' hg.le]

lemma continue_R (hk : 10 ≤ k) (ht : k < 32) (hn : longEnd k < n) (hr : n ≤ limit k) :
    R n k ≤ 97/100 := by
  obtain ⟨_,hk',_⟩ := long_space hk hn
  have hd := D_pos (show 2*k ≤ n by omega)
  have hg := G_pos (show 3 ≤ k by omega) (show 2*k+1 ≤ n by omega)
  have hj := J_pos (show 1 ≤ k by omega)
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs := S_pos (show k ≤ n by omega)
  have h₁ : ((n:ℝ)-1) / D n k ≤ 1/100 := by
    rw [div_le_iff₀ hd]
    linarith only [D_linear hk hn]
  have h₂ : n*((n:ℝ)-k)*S n k / ((k:ℝ)^2 * J k * G n k) ≤ 96/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [product_bound hk ht hn hr,show 0 ≤ (n:ℝ)*k*S n k by positivity]
  rw [R_formula (by omega) (by omega)]
  linarith only [h₁,h₂]

theorem continue_centre (hk : 10 ≤ k) (ht : k < 32)
    (hn : longEnd k < X.card) (hr : X.card ≤ limit k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    Centre X k := by
  intro F hu hf hc
  obtain ⟨_,hk',_⟩ := long_space hk hn
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,high_centre hk ht hn hx hu hf hc hi ?_⟩
  have hR := continue_R hk ht hn hr
  have hR' : R X.card k < 1 := by linarith
  have hq := max_outside_P (by omega) (by omega) (erasure_upper (by omega) hi) hu hf hc hx hm hR'
  rw [le_div_iff₀ (sub_pos.mpr hR')] at hq
  have hs := S_pos (show k ≤ X.card by omega)
  have hj := J_pos (show 1 ≤ k by omega)
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h : 240*P X.card k ≤ S X.card k := by
    apply le_of_mul_le_mul_right _ (mul_pos hp hj)
    rw [mul_assoc,P_formula (by omega) (by omega)]
    linarith only [mul_le_mul_of_nonneg_right (limit_bounds hk ht hr).2 hs.le,mul_pos hp hs]
  linarith only [h,hq,mul_le_mul_of_nonneg_left hR
    (Nat.cast_nonneg (α := ℝ) (outside F x).card),Nat.cast_nonneg (α := ℝ) (outside F x).card]

theorem upper_limit (hk : 10 ≤ k) (hn : 2*k+1 ≤ X.card) (hr : X.card ≤ limit k) : Upper X k := by
  rcases lt_or_ge k 32 with ht|ht
  · apply upper_induction _ (by omega) hn
    intro Y hs hy hi
    rcases le_or_gt Y.card (longEnd k) with h|h
    · exact centre_middle hk ht hy h hi
    exact continue_centre hk ht h ((card_le_card hs).trans hr) hi
  · exact upper_ge_32 ht hn

#print axioms upper_limit
end Furedi.Small
