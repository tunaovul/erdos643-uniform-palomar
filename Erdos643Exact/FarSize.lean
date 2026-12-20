module

public import Erdos643Exact.MiddleParameters

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Direct bounds for the binomial coefficients above k³. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {n k a : ℕ}

lemma J_growth (hk : 1 ≤ k) : 3 * J k ≤ J (k+1) := by
  have e (i : ℕ) (hi : 1 ≤ i) : 2 * J i = bin i i := by
    rw [J_twice hi, N, bin, two_mul]
  have h : 3 * bin k k ≤ bin (k+1) (k+1) := by
    rw [bin_right, bin_left, Nat.cast_add, Nat.cast_one,
      show (k : ℝ)+1+k+1 = 2*(k+1) by ring]
    have h₀ : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h₁ := bin_pos k k
    field_simp
    linarith
  linarith only [h,e k hk,e (k+1) (by omega)]

lemma J_large (hk : 32 ≤ k) : 3 * (k : ℝ)^12 ≤ 4 * J k := by
  induction k, hk using Nat.le_induction with
  | base =>
    unfold J
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    norm_num
  | succ k hk ih =>
    have h : (32 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_add, Nat.cast_one]
    have h' := pow_le_pow_left₀ (show (0 : ℝ) ≤ k+1 by positivity)
      (show (k : ℝ)+1 ≤ 33/32*k by linarith) 12
    rw [mul_pow] at h'
    linarith only [ih,h',J_growth (show 1 ≤ k by omega),show (0 : ℝ) ≤ (k : ℝ)^12 by positivity]

/-- One factor in the ratio of binomial coefficients already suffices. -/
lemma G_fraction (hk : 3 ≤ k) (hn : 2*k+1 ≤ n) (ha : a * (k-1) ≤ n-k-1) :
    ((a : ℝ)-1) * D n k ≤ a * G n k := by
  let w := n-k-1
  let c := n-2*k
  have he := Nat.choose_mul_succ_eq (n-k-2) c
  rw [show n-k-2+1 = w by unfold w; omega, show w-c = k-1 by unfold w c; omega] at he
  have hd : D n k = (w.choose c : ℝ) := D_eq (by omega) (by omega)
  have hh : a * (n-k-3).choose c ≤ w.choose c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < w by unfold w; omega)
    calc
      _ ≤ a * (n-k-2).choose c * w := Nat.mul_le_mul_right w
        (Nat.mul_le_mul_left _ (Nat.choose_le_choose c (by omega)))
      _ = w.choose c * (a * (k-1)) := by rw [Nat.mul_assoc, he, Nat.mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ ha
  have h : (a : ℝ) * (n-k-3).choose c ≤ D n k := by rw [hd]; exact_mod_cast hh
  unfold c at h
  rw [G]
  linarith only [h]

lemma choose_delete (v t j : ℕ) (ht : 1 ≤ t) :
    v.choose t ≤ (v-j).choose t + j * (v-1).choose (t-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : j < v
    · have e := Nat.choose_succ_left (v-j-1) t ht
      rw [Nat.sub_add_cancel (show 1 ≤ v-j by omega)] at e
      rw [Nat.succ_mul, show v-(j+1) = v-j-1 by omega]
      have hc := Nat.choose_le_choose (t-1) (show v-j-1 ≤ v-1 by omega)
      omega
    · rw [show v-(j+1) = v-j by omega, Nat.succ_mul]
      omega

lemma D_delete (hk : 2 ≤ k) (hn : k+1 ≤ n) (ha : a * k * (k-1) ≤ n-1) :
    ((a : ℝ)-1) * S n k ≤ a * D n k := by
  have h := choose_delete (n-1) (k-1) k (by omega)
  rw [show n-1-1 = n-2 by omega, show k-1-1 = k-2 by omega] at h
  have e := Nat.add_one_mul_choose_eq (n-2) (k-2)
  rw [show n-2+1 = n-1 by omega, show k-2+1 = k-1 by omega] at e
  have h' : a * (k * (n-2).choose (k-2)) ≤ (n-1).choose (k-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n-1 by omega)
    calc
      _ = a * k * ((n-1) * (n-2).choose (k-2)) := by ring
      _ = (n-1).choose (k-1) * (a*k*(k-1)) := by rw [e]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha
  have h'' : a * (n-1).choose (k-1) ≤ a * (n-1-k).choose (k-1) + (n-1).choose (k-1) := by
    apply (Nat.mul_le_mul_left a h).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add_left h' _
  have h₃ : (a : ℝ) * S n k ≤ a * D n k + S n k := by unfold S D; exact_mod_cast h''
  linarith only [h₃]

lemma cube_lower (hk : 32 ≤ k) (hn : k^3 < n) : 32*k*k ≤ n-1 := by
  have h := Nat.mul_le_mul_right (k*k) hk
  rw [← mul_assoc, ← mul_assoc] at h
  exact h.trans (by rw [show k*k*k = k^3 by ring]; omega)

lemma far_D (hk : 32 ≤ k) (hn : k^3 < n) : 31 * S n k ≤ 32 * D n k := by
  have h := cube_lower hk hn
  have h' : 32*k ≤ 32*k*k := Nat.le_mul_of_pos_right _ (by omega)
  have p := D_delete (show 2 ≤ k by omega) (show k+1 ≤ n by omega)
    ((Nat.mul_le_mul_left (32*k) (Nat.sub_le k 1)).trans h)
  norm_num at p
  exact p

lemma far_G (hk : 32 ≤ k) (hn : k^3 < n) : 31 * D n k ≤ 32 * G n k := by
  have h := cube_lower hk hn
  have h' := Nat.mul_le_mul_left (32*k) hk
  have p := G_fraction (show 3 ≤ k by omega) (show 2*k+1 ≤ n by omega)
    (show 32*(k-1) ≤ n-k-1 by omega)
  norm_num at p
  exact p

end Furedi.Spectral
