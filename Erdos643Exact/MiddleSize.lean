module

public import Erdos643Exact.FarCentre

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform size comparisons for n ≥ 3k, §6. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {k n : ℕ}

lemma S_step (hk : 1 ≤ k) (hn : k ≤ n) :
    S (n+1) k * ((n : ℝ)-k+1) = S n k * n := by
  have h := Nat.choose_mul_succ_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), show n-(k-1) = n-k+1 by omega] at h
  rw [S, S, Nat.add_sub_cancel, ← Nat.cast_sub hn]
  exact_mod_cast h.symm

lemma D_step (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    D (n+1) k * ((n : ℝ)-2*k+1) = D n k * ((n : ℝ)-k) := by
  have h := S_step hk (show k ≤ n-k by omega)
  rw [S, S, Nat.add_sub_cancel, Nat.cast_sub (show k ≤ n by omega),
    show (n : ℝ)-k-k = n-2*(k : ℝ) by ring] at h
  rw [D, D, Nat.add_sub_cancel, show n-1-k = n-k-1 by omega]
  exact h

lemma S_D_anti (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    S (n+1) k / D (n+1) k ≤ S n k / D n k := by
  have h₁ := S_step hk (show k ≤ n by omega)
  have h₂ := D_step hk hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 2*(k : ℝ) ≤ n := by exact_mod_cast hn
  have hd := D_pos hn
  have hs := S_pos (show k ≤ n by omega)
  rw [div_le_div_iff₀ (D_pos (by omega)) hd]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (n-k+1 : ℝ)*(n-2*k+1 : ℝ) by
    exact mul_pos (by linarith) (by linarith))
  have h : (n : ℝ) * (n-2*k+1) ≤ (n-k : ℝ)*(n-k+1 : ℝ) := by nlinarith
  linarith only [congrArg (fun a : ℝ => a * D n k * (n-2*k+1 : ℝ)) h₁,
    congrArg (fun a : ℝ => a * S n k * (n-k+1 : ℝ)) h₂,
    mul_le_mul_of_nonneg_right h (mul_nonneg hs.le hd.le)]

lemma S_D_diag (hk : 1 ≤ k) :
    S (3*k) k / D (3*k) k = ratio k k / 3 := by
  have hs := S_mul hk (show k ≤ 3*k by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hs
  have e : 3 * S (3*k) k = N (3*k) k := by
    apply mul_right_cancel₀ (show (k : ℝ) ≠ 0 by exact_mod_cast (show k ≠ 0 by omega))
    linarith
  have h : D (3*k) k = bin (k-1) k := by
    rw [show 3*k = 2*k+k by omega, D_bin hk]
  have e' : N (3*k) k = bin (2*k) k := by
    rw [N, bin, show 3*k = 2*k+k by omega]
  rw [h, ratio, ← e', ← e]
  ring

lemma S_D_bound (hk : 1 ≤ k) (hn : 3*k ≤ n) :
    S n k / D n k ≤ ratio k k / 3 := by
  induction n, hn using Nat.le_induction with
  | base => exact (S_D_diag hk).le
  | succ n hn ih => exact (S_D_anti hk (by omega)).trans ih

lemma S_le_pow_D (hk : 1 ≤ k) (hn : 3*k ≤ n) :
    S n k ≤ 2^k * D n k := by
  rw [← div_le_iff₀ (D_pos (by omega))]
  apply (S_D_bound hk hn).trans
  have h := ratio_power hk hk
  rw [pow_succ] at h
  linarith [ratio_pos k k]

lemma middle_G (hk : 3 ≤ k) (hn : 3*k ≤ n) : D n k ≤ 2 * G n k := by
  have e := G_fraction hk (show 2*k+1 ≤ n by omega) (show 2*(k-1) ≤ n-k-1 by omega)
  norm_num at e
  exact e

lemma S_le_pow_G (hk : 3 ≤ k) (hn : 3*k ≤ n) :
    S n k ≤ 2 * 2^k * G n k := by
  apply (S_le_pow_D (by omega) hn).trans
  linarith only [mul_le_mul_of_nonneg_left (middle_G hk hn)
    (show (0 : ℝ) ≤ 2^k by positivity)]

end Furedi.Spectral
