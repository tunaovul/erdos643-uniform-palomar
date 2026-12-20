module

public import Erdos643Exact.Average
public import Mathlib.Tactic.Positivity

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Binomial ratios in §5.4. The coordinates of bin are the two parts of a split. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral

def bin (a b : ℕ) : ℝ := (a+b).choose b

lemma bin_pos (a b : ℕ) : 0 < bin a b :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

lemma bin_symm (a b : ℕ) : bin a b = bin b a := by
  rw [bin, bin, Nat.add_comm b a, Nat.choose_symm_add]

lemma bin_right (a b : ℕ) :
    bin a (b+1) = bin a b * ((a : ℝ) + b + 1) / (b+1) := by
  apply (eq_div_iff (by positivity : (b : ℝ)+1 ≠ 0)).mpr
  unfold bin
  have e := Nat.add_one_mul_choose_eq (a+b) b
  rw [← Nat.add_assoc a b 1, mul_comm _ ((a : ℝ)+b+1)]
  exact_mod_cast e.symm

lemma bin_left (a b : ℕ) :
    bin (a+1) b = bin a b * ((a : ℝ) + b + 1) / (a+1) := by
  rw [bin_symm, bin_right, bin_symm b a, add_comm (b : ℝ) a]

def ratio (k c : ℕ) : ℝ := bin (2*k) c / bin (k-1) c

lemma ratio_pos (k c : ℕ) : 0 < ratio k c := div_pos (bin_pos ..) (bin_pos ..)

lemma D_bin {k : ℕ} (hk : 1 ≤ k) (c : ℕ) : D (2*k+c) k = bin (k-1) c := by
  unfold D bin
  rw [show 2*k+c-1-k = k-1+c by omega, Nat.choose_symm_add]

lemma ratio_eq {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    ratio k c * D (2*k+c) k = ((2*k+c).choose (2*k) : ℝ) := by
  rw [D_bin hk, ratio, div_mul_cancel₀ _ (bin_pos ..).ne', bin, Nat.choose_symm_add]

lemma ratio_succ {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    ratio k (c+1) = ratio k c * (2*(k : ℝ)+c+1) / (k+c) := by
  unfold ratio
  rw [bin_right, bin_right, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show (k : ℝ)-1+c+1 = k+c by ring]
  have h : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have := bin_pos (k-1) c
  field_simp

lemma ratio_one {k : ℕ} (hk : 1 ≤ k) :
    ratio k 1 = (2*(k : ℝ)+1)/k := by
  have h : ratio k 0 = 1 := by simp [ratio, bin]
  simpa [h] using ratio_succ hk 0

lemma ratio_diag_succ {k : ℕ} (hk : 1 ≤ k) :
    ratio (k+1) (k+1) =
      ratio k k * (3*(3*(k : ℝ)+2)*(3*k+1)) / (4*(2*(k : ℝ)+1)^2) := by
  have e : bin k k = bin (k-1) k * 2 := by
    have h := bin_left (k-1) k
    rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one] at h
    rw [h, sub_add_cancel]
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
    field_simp
    ring
  unfold ratio
  rw [Nat.add_sub_cancel, show 2*(k+1) = 2*k+1+1 by omega,
    bin_right, bin_left, bin_left, bin_right, e]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  have := bin_pos (k-1) k
  field_simp
  ring

lemma ratio_diag_le {k : ℕ} (hk : 1 ≤ k) :
    ratio (k+1) (k+1) ≤ ratio k k * (27/16) := by
  rw [ratio_diag_succ hk, div_le_iff₀ (by positivity), mul_assoc (ratio k k) (27/16)]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos k k).le
  linarith

end Furedi.Spectral
