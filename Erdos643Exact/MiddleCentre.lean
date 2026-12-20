module

public import Erdos643Exact.MiddleSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Equation (6.5), with stronger constants on the range up to k³. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k n : ℕ} {x : V}

lemma exp_middle (hk : 32 ≤ k) : 64 * (k : ℝ)^5 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (32 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) k]
    have h' := pow_le_pow_left₀ (show (0 : ℝ) ≤ k+1 by positivity)
      (show (k : ℝ)+1 ≤ 33/32*k by linarith) 5
    rw [mul_pow] at h'
    linarith only [h',ih,show (0 : ℝ) ≤ (k : ℝ)^5 by positivity]

lemma exp_large (hk : 300 ≤ k) : 64 * (k : ℝ)^13 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 120 ≤ 300))
    norm_num
  | succ k hk ih =>
    have h : (300 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) k]
    have h' := pow_le_pow_left₀ (show (0 : ℝ) ≤ k+1 by positivity)
      (show (k : ℝ)+1 ≤ 301/300*k by linarith) 13
    rw [mul_pow] at h'
    linarith only [h',ih,show (0 : ℝ) ≤ (k : ℝ)^13 by positivity]

lemma R_small (hk : 32 ≤ k) (hn : 3*k ≤ n) (h : 64*(n : ℝ)^2 ≤ k * (2:ℝ)^k) :
    R n k ≤ 1/10 := by
  have hn' : 2*k+1 ≤ n := by omega
  have hd := D_pos (show 2*k ≤ n by omega)
  have hg := G_pos (show 3 ≤ k by omega) hn'
  have hj := J_pos (show 1 ≤ k by omega)
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs := S_pos (show k ≤ n by omega)
  have hc := near_N_lower hk (show 2*k ≤ 2*k by omega)
  rw [← J_twice (by omega)] at hc
  have hn₁ : (3:ℝ)*k ≤ n := by exact_mod_cast hn
  have h₂ : (k : ℝ) ≤ 2^k := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [h, hn₁, hp, sq_nonneg (n : ℝ)]
  have h₃ : 32 * (n : ℝ) ≤ J k := by
    apply le_of_mul_le_mul_left _ hp
    have h₆ : 64*(n : ℝ)*k ≤ (2:ℝ)^k * 2^k := by
      have h₇ : (n : ℝ)*k ≤ (n : ℝ)^2 := by nlinarith
      linarith only [h,h₇,mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ 2^k by positivity)]
    linarith only [h₆,hc]
  have a : ((n : ℝ)-1) / D n k ≤ 1/32 := by
    rw [div_le_iff₀ hd]
    linarith only [h₃,D_ge_J (by omega) hn]
  have b : n * ((n : ℝ)-k) * S n k / ((k : ℝ)^2 * J k * G n k) ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : 32*(n : ℝ)^2 * (2:ℝ)^k ≤ (k : ℝ)^2 * J k := by
      linarith only [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 2^k by positivity),
        mul_lt_mul_of_pos_left hc hp]
    have he : (n : ℝ) * ((n : ℝ)-k) ≤ (n : ℝ)^2 := by
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]
    linarith only [mul_le_mul_of_nonneg_right he hs.le,
      mul_le_mul_of_nonneg_right (S_le_pow_G (by omega) hn) (sq_nonneg (n : ℝ)),
      mul_le_mul_of_nonneg_right h₁ hg.le]
  rw [R_formula (by omega) hn']
  linarith only [a,b]

lemma R_middle (hk : 32 ≤ k) (hn : 3*k ≤ n) (hn' : n ≤ k^3) :
    R n k ≤ 1/10 := by
  apply R_small hk hn
  have h : (n : ℝ) ≤ (k : ℝ)^3 := by exact_mod_cast hn'
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) h 2,
    mul_le_mul_of_nonneg_left (exp_middle hk) (Nat.cast_nonneg (α := ℝ) k)]

lemma R_large (hk : 300 ≤ k) (hn : 3*k ≤ n) (hn' : n ≤ k^7) :
    R n k ≤ 1/10 := by
  apply R_small (by omega) hn
  have h : (n : ℝ) ≤ (k : ℝ)^7 := by exact_mod_cast hn'
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) h 2,
    mul_le_mul_of_nonneg_left (exp_large hk) (Nat.cast_nonneg (α := ℝ) k)]

theorem middle_centre (hk : 32 ≤ k) (hn : 3*k < X.card)
    (hr : R X.card k ≤ 1/10) (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hx : x ∈ X) (hmax : MaxDegree F X x) :
    9 * ((outside F x).card : ℝ) ≤ 10 * P X.card k := by
  have hr' : R X.card k < 1 := by linarith
  have hq := max_outside_P (by omega) (by omega) hi hu hf hc hx hmax hr'
  rw [le_div_iff₀ (sub_pos.mpr hr')] at hq
  linarith only [hq,mul_le_mul_of_nonneg_left hr
    (Nat.cast_nonneg (α := ℝ) (outside F x).card)]

end Furedi.Spectral
