module

public import Erdos643Exact.DistanceRatio

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A lower bound for the clique size in (7.2) when d > k/4. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {k h u : ℕ}

private lemma bin_step (hu : 75 ≤ u) (a : ℕ) (ha : a ≤ 4*u+2) :
    bin a u * (31/25) ≤ bin (a+1) u := by
  have he : 6 * ((a : ℝ) + 1) ≤ 25*u := by exact_mod_cast (show 6*(a+1) ≤ 25*u by omega)
  rw [bin_left, le_div_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (bin_pos ..).le
  linarith

private lemma bin_jump (hu : 75 ≤ u) :
    11 * bin (4*u-1) u ≤ bin (4*(u+1)-1) (u+1) := by
  let a := 4*u-1
  have ha : 4*(u+1)-1 = a+4 := by unfold a; omega
  have hu' : (75 : ℝ) ≤ u := by exact_mod_cast hu
  have h : bin (a+4) u * (49/10) ≤ bin (a+4) (u+1) := by
    rw [bin_right, le_div_iff₀ (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (bin_pos ..).le
    have e : ((a+4 : ℕ) : ℝ) = 4*u+3 := by
      exact_mod_cast (show a+4 = 4*u+3 by unfold a; omega)
    linarith
  rw [ha]
  change 11 * bin a u ≤ _
  linarith only [h,bin_pos a u,bin_step hu a (by unfold a; omega),
    bin_step hu (a+1) (by unfold a; omega),bin_step hu (a+2) (by unfold a; omega),
    bin_step hu (a+3) (by unfold a; omega)]

lemma bin_quarter (hu : 75 ≤ u) : (11:ℝ)^u ≤ bin (4*u-1) u := by
  induction u,hu using Nat.le_induction with
  | base =>
    rw [bin, Nat.choose_eq_factorial_div_factorial (by decide)]
    norm_num
  | succ u hu ih =>
    rw [pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (bin_jump hu)

set_option exponentiation.threshold 500 in
private lemma quarter_arith (hu : 75 ≤ u) :
    2 * (4*(u:ℝ)+4)^3 * (27/16:ℝ)^(4*u+3) ≤ 11^u := by
  induction u,hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have h : (75 : ℝ) ≤ u := by exact_mod_cast hu
    have h₁ : (4*((u:ℝ)+1)+4)^3 ≤ (77/76)^3 * (4*(u:ℝ)+4)^3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [Nat.cast_add,Nat.cast_one, show 4*(u+1)+3 = (4*u+3)+4 by omega,
      pow_add, pow_succ (11:ℝ)]
    linarith only [ih, mul_le_mul_of_nonneg_right h₁
      (show (0 : ℝ) ≤ (27/16:ℝ)^(4*u+3) by positivity),
      show (0 : ℝ) ≤ 11^u by positivity]

lemma clique_choose (hh : h < k) (hu : u < k-h) :
    (k-1+u).choose u ≤ cliqueSize k h := by
  rw [← Nat.choose_symm_add, cliqueSize, Nat.choose_symm_of_eq_add (n := 2*k-2-h)
    (a := k-1-h) (b := k-1) (by omega)]
  exact Nat.choose_le_choose _ (by omega)

lemma clique_quarter (hk : 300 ≤ k) (hh : h < k) (hd : k < 4*(k-h)) :
    2 * (k+1 : ℝ) * ((k:ℝ)^2 * (27/16:ℝ)^k) ≤ cliqueSize k h := by
  let u := k/4
  have hu : 75 ≤ u := by unfold u; omega
  have hb : bin (4*u-1) u ≤ (cliqueSize k h : ℝ) := by
    apply Nat.cast_le.mpr
    exact (Nat.choose_le_choose _ (show 4*u-1+u ≤ k-1+u by unfold u; omega)).trans
      (clique_choose hh (by unfold u; omega))
  apply le_trans _ ((quarter_arith hu).trans ((bin_quarter hu).trans hb))
  have h₁ : (k : ℝ)+1 ≤ 4*u+4 := by
    exact_mod_cast (show k+1 ≤ 4*u+4 by unfold u; omega)
  have h₂ : (27/16:ℝ)^k ≤ (27/16:ℝ)^(4*u+3) :=
    pow_le_pow_right₀ (by norm_num) (by unfold u; omega)
  have h₃ : ((k:ℝ)+1)*(k:ℝ)^2 ≤ (4*(u:ℝ)+4)^3 := by
    rw [pow_succ _ 2]
    rw [mul_comm ((k:ℝ)+1)]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ) ≤ 4*u+4) 2)
      h₁ (by positivity) (by positivity)
  linarith only [mul_le_mul h₃ h₂ (by positivity) (by positivity)]

end Furedi.Spectral
