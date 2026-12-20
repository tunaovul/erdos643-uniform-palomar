module

public import Erdos643Exact.NearInter

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Estimates for the disjointness parameters in §5.4. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {k c : ℕ}

lemma ratio_power (hk : 1 ≤ k) (hc : 1 ≤ c) : ratio k c ≤ 2^(c+1) := by
  have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
  induction c, hc using Nat.le_induction with
  | base => rw [ratio_one hk, div_le_iff₀ (by linarith)]; norm_num; linarith
  | succ a ha ih =>
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    rw [ratio_succ hk, div_le_iff₀ (by linarith), pow_succ _ (a+1)]
    linarith only [mul_le_mul_of_nonneg_left ha' (ratio_pos k a).le,
      mul_le_mul_of_nonneg_right ih (show 0 ≤ (k : ℝ)+a by positivity)]

lemma ratio_le_D (hk : 32 ≤ k) (hc : 2 ≤ c) (hck : c ≤ k) :
    (k : ℝ)^2 * ratio k c ≤ 10 * D (2*k+c) k := by
  have hk' : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  rw [D_bin (by omega)]
  induction c, hc using Nat.le_induction with
  | base =>
    rw [ratio_succ (by omega) 1, ratio_one (by omega), bin_right _ 1,
      show bin (k-1) 1 = (k : ℝ) by
        rw [bin, Nat.choose_one_right, Nat.sub_add_cancel (by omega)], Nat.cast_one,
      show 2*(k : ℝ)+1+1 = 2*(k+1) by ring, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp
    nlinarith
  | succ a ha ih =>
    have hle : (a : ℝ) ≤ k := by exact_mod_cast (show a ≤ k by omega)
    have hl : (2*(k : ℝ)+a+1)/(k+a) ≤ (k+a)/(a+1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have he := mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg (k : ℝ)) (ratio_pos k a).le)
    have he' := mul_le_mul_of_nonneg_right (ih (by omega))
      (show (0 : ℝ) ≤ (k+(a : ℝ))/(a+1) by positivity)
    rw [ratio_succ (by omega), bin_right, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
      show (k : ℝ)-1+a+1 = k+a by ring]
    simpa only [mul_div_assoc, mul_assoc] using he.trans he'

lemma G_lower (hk : 3 ≤ k) (hck : c ≤ k) :
    (c : ℝ) * D (2*k+c) k ≤ 2*k * G (2*k+c) k := by
  have h₁ := bin_left (k-2) c
  rw [show k-2+1 = k-1 by omega, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat] at h₁
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [eq_div_iff (by linarith)] at h₁
  have he : bin (k-2) c ≤ bin (k-1) c :=
    Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have h₂ : ((2*k+c-k-3).choose (2*k+c-2*k) : ℝ) ≤ bin (k-2) c := by
    rw [show 2*k+c-2*k = c by omega]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have hc' : (c : ℝ) ≤ k := by exact_mod_cast hck
  rw [G, D_bin (by omega)]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg (sub_nonneg.mpr (show (k : ℝ)-1+c ≤ 2*k by linarith)) (sub_nonneg.mpr he)]

lemma E_estimate (hk : 3 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k) :
    (c : ℝ) * E (2*k+c) k ≤ 4*k * ratio k c := by
  have hg := G_pos hk (show 2*k+1 ≤ 2*k+c by omega)
  have hd := D_pos (show 2*k ≤ 2*k+c by omega)
  have hs := S_pos (show k ≤ 2*k+c by omega)
  have hm : 0 ≤ M (2*k+c) k := Nat.cast_nonneg _
  rw [E, ← mul_div_assoc, div_le_iff₀ hg, ← ratio_eq (by omega)]
  have h := mul_le_mul_of_nonneg_left (G_lower hk hck) (ratio_pos k c).le
  have h' : (0 : ℝ) ≤ (c : ℝ) *
      (D (2*k+c) k * M (2*k+c) k * (((2*k+c-1)/k : ℕ) : ℝ) / S (2*k+c) k) := by positivity
  linarith only [h,h']

lemma E_first (hk : 3 ≤ k) : E (2*k+1) k ≤ k+1 := by
  have hd : D (2*k+1) k = (k : ℝ) := by
    rw [D_bin (by omega), bin, Nat.choose_one_right, Nat.sub_add_cancel (by omega)]
  have hg : G (2*k+1) k = 2 := by
    rw [G, hd, show 2*k+1-2*k = 1 by omega, Nat.choose_one_right,
      show 2*k+1-k-3 = k-2 by omega, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    ring
  have hs := S_pos (show k ≤ 2*k+1 by omega)
  rw [E, hg, hd, Nat.choose_succ_self_right, M_eq,
    floor_two (by omega) (by omega)]
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) k]

end Furedi.Spectral
