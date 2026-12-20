module

public import Erdos643Exact.Diagonal

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Endpoint comparison for the ratio w(h)/P_c. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral

private def quotient (k u c : ℕ) := bin u c / ratio k c

private def slope (k u c : ℕ) : ℝ :=
  (u : ℝ) * (k-1 : ℝ) - c * ((k : ℝ)+1-u)

private lemma slope_anti {k u a b : ℕ} (hu : u ≤ k+1) (hab : a ≤ b) :
    slope k u b ≤ slope k u a := by
  have h : (u : ℝ) ≤ k+1 := by exact_mod_cast hu
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (sub_nonneg.mpr h)) _

private lemma quotient_step {k : ℕ} (hk : 1 ≤ k) (u c : ℕ) :
    quotient k u (c+1) - quotient k u c =
      (quotient k u c / (((c : ℝ)+1) * (2*(k : ℝ)+c+1))) * slope k u (c+1) := by
  unfold quotient slope
  rw [bin_right, ratio_succ hk, Nat.cast_add, Nat.cast_one]
  have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have h := ratio_pos k c
  field_simp
  ring

private lemma quotient_left {k u c : ℕ} (hk : 1 ≤ k) (hu : u ≤ k+1)
    (hc : 1 ≤ c) (hh : 0 ≤ slope k u c) :
    quotient k u 1 ≤ quotient k u c := by
  induction c, hc using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih =>
    apply (ih (hh.trans (slope_anti hu (Nat.le_succ _)))).trans
    rw [← sub_nonneg, quotient_step hk]
    have hp : 0 < quotient k u a := div_pos (bin_pos ..) (ratio_pos ..)
    exact mul_nonneg (by positivity) hh

private lemma quotient_right {k u c : ℕ} (hk : 1 ≤ k) (hu : u ≤ k+1)
    (hc : c ≤ k) (hh : slope k u c ≤ 0) :
    quotient k u k ≤ quotient k u c := by
  induction hc using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ a _ ih =>
    have h := (slope_anti hu (Nat.le_succ a)).trans hh
    apply (ih h).trans
    rw [← sub_nonpos, quotient_step hk]
    have hp : 0 < quotient k u a := div_pos (bin_pos ..) (ratio_pos ..)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

theorem endpoint_comparison {k c : ℕ} (hk : 32 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k) :
    2 * ratio k c < bin (k/4+1) c := by
  let u := k/4+1
  have hu : u ≤ k+1 := by unfold u; omega
  change 2 * ratio k c < bin u c
  rw [← lt_div_iff₀ (ratio_pos k c)]
  rcases le_total 0 (slope k u c) with h|h
  · apply lt_of_lt_of_le _ (quotient_left (by omega) hu hc h)
    rw [quotient, lt_div_iff₀ (ratio_pos k 1), ratio_one (by omega), bin, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_one, ← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hu' : (9 : ℝ) ≤ u := by exact_mod_cast (show 9 ≤ u by unfold u; omega)
    have hk' : (32 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  · apply lt_of_lt_of_le _ (quotient_right (by omega) hu hck h)
    exact (lt_div_iff₀ (ratio_pos k k)).mpr (diag_bound k hk)

lemma weight_gt_ratio {c k h : ℕ} (hk : 32 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k)
    (hh : 3*k < 10*h) : 2 * ratio k c < (weight c h : ℝ) := by
  apply (endpoint_comparison hk hc hck).trans_le
  unfold bin weight
  exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))

end Furedi.Spectral
