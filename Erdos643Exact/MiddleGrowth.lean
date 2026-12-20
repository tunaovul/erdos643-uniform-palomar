module

public import Erdos643Exact.CliqueGrowth

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The numerical comparison in Proposition 13 for k ≥ 300, first case. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {n k h : ℕ}

lemma diag_power (hk : 1 ≤ k) : ratio k k / 3 ≤ (27/16:ℝ)^k := by
  induction k,hk using Nat.le_induction with
  | base => rw [ratio_one (by decide)]; norm_num
  | succ k hk ih =>
    rw [pow_succ]
    linarith only [ratio_diag_le hk, ih]

lemma tau_cube (hk : 1 ≤ k) (hn' : n ≤ k^3) : tau n k ≤ (k:ℝ)^2 := by
  rw [tau,div_le_iff₀ (Nat.cast_pos.mpr hk), ← pow_succ]
  exact_mod_cast hn'

lemma Theta_global (hk : 1 ≤ k) (hn : 3*k ≤ n) (hn' : n ≤ k^3) :
    Theta n k ≤ (k:ℝ)^2 * (27/16:ℝ)^k := by
  rw [Theta_formula hk (by omega)]
  have hs := (S_pos (show k ≤ n by omega)).le
  have hd := D_pos (show 2*k ≤ n by omega)
  exact mul_le_mul (by linarith only [tau_cube hk hn']) ((S_D_bound hk hn).trans (diag_power hk))
    (div_nonneg hs hd.le) (sq_nonneg _)

set_option exponentiation.threshold 500 in
lemma exp_middle_large (hk : 300 ≤ k) : 20 * (k:ℝ)^3 * (18/5:ℝ)^k < 9 * 4^k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (300 : ℝ) ≤ k := by exact_mod_cast hk
    have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ k+1 by positivity)
      (show (k : ℝ)+1 ≤ 301/300*k by linarith) 3
    rw [mul_pow] at hp
    rw [Nat.cast_add,Nat.cast_one,pow_succ (18/5:ℝ),pow_succ (4:ℝ)]
    linarith only [ih,mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ (18/5:ℝ)^k by positivity),
      show (0 : ℝ) ≤ 4^k by positivity]

lemma J_exp (hk : 300 ≤ k) : 10 * (k:ℝ)^2 * (18/5:ℝ)^k < 9 * J k := by
  have he := near_N_lower (show 32 ≤ k by omega) (show 2*k ≤ 2*k by omega)
  rw [← J_twice (by omega), ← mul_pow, show (2:ℝ)*2 = 4 by norm_num] at he
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) k)
  linarith only [he,exp_middle_large hk]

lemma quarter_excluded (hk : 300 ≤ k) (hn : 3*k ≤ n) (hn' : n ≤ k^3)
    (hh : h < k) (hu : (cliqueSize k h : ℝ) < 2 * (k+1 : ℝ) * Theta n k) :
    4*(k-h) ≤ k := by
  by_contra! hd
  exact (hu.trans_le (mul_le_mul_of_nonneg_left (Theta_global (by omega) hn hn')
    (by positivity))).not_ge (clique_quarter hk hh hd)

/-- Given Θ ≤ k²a^k and a b ≤ 18/5, the distance inequality implies b^k < (2τ)^d. -/
lemma power_distance (hk : 300 ≤ k) (hn : 3*k ≤ n) (hl : k ≤ 2*h) (hh : h < k)
    (hw : 9 * (weight (n-2*k) h : ℝ) ≤ 10 * P n k) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 18/5)
    (ht : Theta n k ≤ (k:ℝ)^2 * a^k) :
    b^k < (2*tau n k)^(k-h) := by
  by_contra! e
  have hp := tau_pos (show 1 ≤ k by omega) (show k ≤ n by omega)
  have p := mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 10))
    e (by positivity) (by positivity)
  have h₁ := pow_le_pow_left₀ (mul_nonneg ha hb) hab k
  rw [mul_pow] at h₁
  linarith only [J_exp hk,J_distance (by omega) (by omega) hl hh hw,p,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (k:ℝ))]

lemma middle_ten (hk : 300 ≤ k) (hn : 3*k+2 ≤ n) (hn' : n ≤ k^3)
    (ht : tau n k ≤ 10) : MiddleTest n k := by
  intro h hl hh hw hu
  have hu := relax_clique (by omega) (by omega) hu
  have hd := quarter_excluded hk (by omega) hn' hh hu
  have e := power_distance hk (by omega) hl hh hw (by norm_num : (0:ℝ) ≤ 27/16)
    (by norm_num : (0:ℝ) ≤ 17/8) (by norm_num) (Theta_global (by omega) (by omega) hn')
  have hp := tau_pos (show 1 ≤ k by omega) (show k ≤ n by omega)
  apply e.not_ge
  calc
    _ ≤ ((17/8:ℝ)^4)^(k-h) := pow_le_pow_left₀ (by positivity) (by norm_num; linarith) _
    _ = (17/8:ℝ)^(4*(k-h)) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd

end Furedi.Spectral
