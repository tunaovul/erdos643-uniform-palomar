module

public import Erdos643Exact.Ratios
public import Mathlib.Tactic.NormNum.NatFactorial

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! At c = k we can replace (5.5) by induction in steps of four.
This keeps the endpoint comparison valid starting at k = 32. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral

private lemma bin_fac (a b : ℕ) :
    bin a b = (((a+b).factorial / (b.factorial * a.factorial) : ℕ) : ℝ) := by
  rw [bin, Nat.choose_eq_factorial_div_factorial (by omega), Nat.add_sub_cancel]

private lemma diag32 : 2 * ratio 32 32 < bin (32/4+1) 32 := by
  norm_num [ratio, bin_fac]

private lemma diag33 : 2 * ratio 33 33 < bin (33/4+1) 33 := by
  norm_num [ratio, bin_fac]

private lemma diag34 : 2 * ratio 34 34 < bin (34/4+1) 34 := by
  norm_num [ratio, bin_fac]

private lemma diag35 : 2 * ratio 35 35 < bin (35/4+1) 35 := by
  norm_num [ratio, bin_fac]

private lemma slow_step {u a : ℕ} (h : a+1 ≤ 5*u) :
    bin u a * (6/5) ≤ bin u (a+1) := by
  rw [bin_right, le_div_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bin_pos ..).le
  have he : (a : ℝ) + 1 ≤ 5*u := by exact_mod_cast h
  linarith

private lemma fast_step {u a : ℕ} (h : 3*(u+1) ≤ a) :
    bin u a * 4 ≤ bin (u+1) a := by
  rw [bin_left, le_div_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bin_pos ..).le
  have he : 3 * ((u : ℝ) + 1) ≤ a := by exact_mod_cast h
  linarith

private lemma diag_step (k : ℕ) (hk : 32 ≤ k)
    (ih : 2 * ratio k k < bin (k/4+1) k) :
    2 * ratio (k+4) (k+4) < bin ((k+4)/4+1) (k+4) := by
  let u := k/4 + 1
  change 2 * ratio k k < bin u k at ih
  rw [show (k+4)/4+1 = u+1 by unfold u; omega]
  have slow : ∀ a, a ≤ k+3 → bin u a * (6/5) ≤ bin u (a+1) :=
    fun a _ => slow_step (by unfold u; omega)
  have h₀ := bin_pos u k
  linarith only [h₀, ih, slow k (by omega), slow (k+1) (by omega), slow (k+2) (by omega),
    slow (k+3) le_rfl, fast_step (u := u) (a := k+4) (by unfold u; omega),
    ratio_diag_le (k := k) (by omega), ratio_diag_le (k := k+1) (by omega),
    ratio_diag_le (k := k+2) (by omega), ratio_diag_le (k := k+3) (by omega)]

lemma diag_bound (k : ℕ) (hk : 32 ≤ k) : 2 * ratio k k < bin (k/4+1) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 36
    · rcases (show k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 by omega) with rfl|rfl|rfl|rfl
      · exact diag32
      · exact diag33
      · exact diag34
      · exact diag35
    · simpa only [Nat.sub_add_cancel (show 4 ≤ k by omega)] using
        diag_step (k-4) (by omega) (ih (k-4) (by omega) (by omega))

end Furedi.Spectral
