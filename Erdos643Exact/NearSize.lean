module

public import Erdos643Exact.NearRatios
public import Mathlib.Data.Nat.Choose.Central

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Size estimates and the threshold in (5.1). -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {k n c : ℕ}

lemma exp32 (hk : 32 ≤ k) : 1728 * (k : ℝ)^4 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (32 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) k]
    have h' := pow_le_pow_left₀ (show (0 : ℝ) ≤ k+1 by positivity)
      (show (k : ℝ)+1 ≤ 33/32*k by linarith) 4
    rw [mul_pow] at h'
    linarith [show 0 ≤ (k : ℝ)^4 by positivity]

lemma near_N_lower (hk : 32 ≤ k) (hn : 2*k ≤ n) :
    (2 : ℝ)^k * 2^k < k * N n k := by
  have h := (Nat.four_pow_lt_mul_centralBinom k (by omega)).trans_le
    (Nat.mul_le_mul_left k (Nat.choose_le_choose k hn))
  rw [← mul_pow, show (2 : ℝ)*2 = 4 by norm_num, N]
  exact_mod_cast h

lemma near_N_large (hk : 32 ≤ k) (hn : 2*k ≤ n) (hn' : n ≤ 3*k) :
    100 * (n : ℝ) ≤ N n k := by
  have h₁ : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (n : ℝ) ≤ 3*k := by exact_mod_cast hn'
  have h₃ : (k : ℝ)^2 ≤ (k : ℝ)^4 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by linarith)
  linarith only [exp32 hk, h₃, near_N_lower hk hn,
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k), sq_nonneg (k : ℝ),
    mul_le_mul_of_nonneg_left h₄ (show (0 : ℝ) ≤ 2^k by positivity)]

lemma near_S_bounds (hk : 1 ≤ k) (hn : 2*k ≤ n) (hn' : n ≤ 3*k) :
    N n k ≤ 3 * S n k ∧ 2 * S n k ≤ N n k := by
  have e := S_mul hk (show k ≤ n by omega)
  have h := (S_pos (show k ≤ n by omega)).le
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hu : (n : ℝ) ≤ 3*k := by exact_mod_cast hn'
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith [mul_le_mul_of_nonneg_right hl h, mul_le_mul_of_nonneg_right hu h]

lemma near_B_bounds (hk : 2 ≤ k) (hn : 2*k ≤ n) (hn' : n ≤ 3*k) :
    N n k ≤ 6 * B n k ∧ B n k ≤ N n k := by
  obtain ⟨hl,hu⟩ := near_S_bounds (by omega) hn hn'
  have h := (S_pos (show k ≤ n by omega)).le
  have e := B_mul (show 1 ≤ k by omega) (show k+1 ≤ n by omega)
  have hk' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hn'' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb := B_pos (show k+1 ≤ n by omega)
  constructor
  · apply le_of_mul_le_mul_left _ hn''
    linarith only [mul_le_mul_of_nonneg_right hk' h, e, hb,
      mul_le_mul_of_nonneg_left hl hn''.le]
  · have b : B n k ≤ S n k := Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
    linarith

lemma near_E_power (hk : 32 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k) :
    E (2*k+c) k ≤ 8*k * 2^k := by
  have e := E_estimate (by omega) hc hck
  have p := (ratio_power (by omega : 1 ≤ k) hc).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hck 1))
  rw [pow_succ] at p
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < c by linarith)
  linarith only [e, mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hc' (show (0 : ℝ) ≤ 8*k * 2^k by positivity)]

lemma near_E_small (hk : 32 ≤ k) (hn : 2*k+1 ≤ n) (hn' : n ≤ 3*k) :
    4 * E n k * (n : ℝ)^2 < B n k := by
  have h := near_E_power hk (show 1 ≤ n-2*k by omega) (by omega)
  rw [Nat.add_sub_of_le (show 2*k ≤ n by omega)] at h
  have h' : (n : ℝ)^2 ≤ (3*(k : ℝ))^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn') _
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs := mul_lt_mul_of_pos_right (exp32 hk) (show (0 : ℝ) < 2^k by positivity)
  have hb := (near_B_bounds (by omega : 2 ≤ k) (by omega : 2*k ≤ n) hn').1
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hs, near_N_lower hk (by omega : 2*k ≤ n),
    mul_le_mul_of_nonneg_left hb hp.le,
    mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ k*(n : ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ (k : ℝ)^2 * 2^k by positivity)]

end Furedi.Spectral
