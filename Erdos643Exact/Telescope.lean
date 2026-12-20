module

public import Erdos643Exact.WeightBound

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A telescoping bound on the incidence losses in Lemma 5.
At c=k+2, f(j)=(k+2+j)u(j) satisfies f(j)-f(j+1)=(2j+3)u(j).
Larger c only decrease the loss. We use this in both §§7 and 8. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi
open Spectral

variable {k j i c : ℕ}

lemma weight_bin (c j : ℕ) : (weight c (j+1) : ℝ) = bin c j := by
  rw [weight, bin, show c+(j+1)-1 = c+j by omega, Nat.choose_symm_add]

lemma weight_mono_c (h : 1 ≤ i) (hc : c ≤ j) : weight c i ≤ weight j i := by
  unfold weight
  rw [Nat.choose_symm_of_eq_add (n := c+i-1) (b := i-1) (by omega),
    Nat.choose_symm_of_eq_add (n := j+i-1) (b := i-1) (by omega)]
  exact Nat.choose_le_choose _ (by omega)

def lossRatio (k j : ℕ) : ℝ := (k-1).choose j / bin (k+2) j
def potential (k j : ℕ) : ℝ := ((k : ℝ)+2+j) * lossRatio k j

lemma lossRatio_nonneg (k j : ℕ) : 0 ≤ lossRatio k j :=
  div_nonneg (Nat.cast_nonneg _) (bin_pos ..).le

@[simp] lemma lossRatio_zero (k : ℕ) : lossRatio k 0 = 1 := by simp [lossRatio,bin]

lemma potential_step (hj : j < k) :
    potential k (j+1) = ((k : ℝ)-1-j) * lossRatio k j := by
  have e := Nat.choose_succ_right_eq (k-1) j
  have e' := congrArg (fun a : ℕ => (a : ℝ)) e
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (show j ≤ k-1 by omega), Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at e'
  rw [potential, lossRatio, bin_right, lossRatio, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, ← add_assoc]
  have := bin_pos (k+2) j
  field_simp
  linarith only [e']

lemma potential_diff (hj : j < k) :
    potential k j - potential k (j+1) = (2*((j : ℝ)+1)+1) * lossRatio k j := by
  rw [potential_step hj, potential]
  ring

lemma lossRatio_first (hk : 10 ≤ k) : 2 ≤ ∑ j ∈ range 3, lossRatio k j := by
  have h : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := potential_step (show 0 < k by omega)
  have h₂ := potential_step (show 1 < k by omega)
  norm_num [potential] at h₁ h₂
  have p : 2/3 ≤ lossRatio k 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+2+1 by positivity)
    linarith only [h,h₁]
  have q : 1/3 ≤ lossRatio k 2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+2+2 by positivity)
    linarith only [h,h₂, mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ k-1-1 by linarith)]
  norm_num [sum_range_succ]
  linarith

lemma lossRatio_sum (hk : 10 ≤ k) (hi : 3 ≤ i) (hik : i ≤ k) :
    ∑ j ∈ range i, 2*((j : ℝ)+1)*lossRatio k j ≤ (k : ℝ) := by
  have e : (∑ j ∈ range i, 2*((j : ℝ)+1)*lossRatio k j) +
      (∑ j ∈ range i, lossRatio k j) = potential k 0 - potential k i := by
    rw [← sum_add_distrib, ← sum_range_sub' (potential k)]
    exact sum_congr rfl fun j hj => by
      rw [potential_diff ((mem_range.mp hj).trans_le hik), add_mul, one_mul]
  have h₀ : potential k 0 = k+2 := by simp [potential]
  have h₁ : 0 ≤ potential k i := mul_nonneg (by positivity) (lossRatio_nonneg ..)
  have h₂ := (lossRatio_first hk).trans (sum_le_sum_of_subset_of_nonneg (range_mono hi)
    (fun j _ _ => lossRatio_nonneg k j))
  linarith

end Furedi
