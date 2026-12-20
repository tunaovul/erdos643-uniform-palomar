module

public import Erdos643Exact.FullWeights

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The first floor((k−1)/2) terms of (7.1) have a positive uniform lower bound. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral
variable {k c j s v h q : ℕ}

lemma central_three (hj : 15 ≤ j) : 2 * 3^j ≤ (2*j).choose j := by
  have p : (3:ℝ)^j ≤ J j := by
    induction j, hj using Nat.le_induction with
    | base =>
      unfold J
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      norm_num
    | succ a ha ih =>
      rw [pow_succ]
      linarith only [ih, J_growth (show 1 ≤ a by omega)]
  have he := J_twice (show 1 ≤ j by omega)
  unfold N at he
  exact_mod_cast (show 2 * (3:ℝ)^j ≤ (2*j).choose j by linarith only [he,p])

lemma choose_power_compare {a b d : ℕ} (h : ∀ i < s, a-i ≤ d*(b-i)) :
    a.choose s ≤ d^s * b.choose s := by
  induction s with
  | zero => simp
  | succ s ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
    rw [Nat.choose_succ_right_eq, Nat.mul_assoc, Nat.choose_succ_right_eq, pow_succ]
    apply (Nat.mul_le_mul (ih fun i hi => h i (by omega)) (h s (by omega))).trans
    exact le_of_eq (by ring)

lemma choose_fraction_mono (hv : k ≤ v) (hj : j ≤ k) (hs : s ≤ j)
    (hq : 2 * v.choose j ≤ q * k.choose j) : 2 * v.choose s ≤ q * k.choose s := by
  induction hs using Nat.decreasingInduction with
  | self => exact hq
  | of_succ a ha ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k-a by omega)
    calc
      _ ≤ 2 * v.choose a * (v-a) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * v.choose (a+1) * (a+1) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.choose_succ_right_eq]
      _ ≤ q * k.choose (a+1) * (a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_assoc]

lemma prefix_size (hk : 32 ≤ k) (hc : k ≤ c) (hv : v+1 = 2*k+c)
    (hh : k ≤ 2*h) (hq : weight c h ≤ q) (hs : s ≤ (k-1)/2) :
    2 * v.choose s ≤ q * k.choose s := by
  let j := (k-1)/2
  have hj : 15 ≤ j := by unfold j; omega
  have hj' : 2*j ≤ k-1 := by unfold j; omega
  have he : v.choose j ≤ 3^j * (c+j).choose j := choose_power_compare fun i hi => by omega
  have hw : (c+j).choose j ≤ q := by
    rw [← Nat.choose_symm_add]
    exact (Nat.choose_le_choose _ (show c+j ≤ c+h-1 by omega)).trans hq
  have h₁ := (central_three hj).trans (Nat.choose_le_choose j (show 2*j ≤ k by omega))
  apply choose_fraction_mono (by omega : k ≤ v) (by omega : j ≤ k) hs
  exact (Nat.mul_le_mul_left 2 he).trans (by
    rw [← Nat.mul_assoc,Nat.mul_comm q]
    exact Nat.mul_le_mul h₁ hw)

lemma term_nonneg (v k c j : ℕ) : 0 ≤ term v k c j := by unfold term; positivity

lemma prefix_lower (hk : 32 ≤ k) (hc : k ≤ c) (hv : v+1 = 2*k+c)
    (hh : k ≤ 2*h) (hq : weight c h ≤ q) (hp : 0 < q) :
    (∑ j ∈ range ((k-1)/2), term v k c j) ≤ 2 * weightedSum v k c q := by
  rw [weightedSum, mul_sum]
  apply le_trans (b := ∑ j ∈ range ((k-1)/2), 2 * ((c-1).choose j * codegreeTerm v k q (j+1)))
  · apply sum_le_sum
    intro j hj
    have hj' : j+1 ≤ (k-1)/2 := mem_range.mp hj
    have hl := prefix_size hk hc hv hh hq hj'
    have h₁ : (0 : ℝ) < v.choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h₂ : (0 : ℝ) < q := Nat.cast_pos.mpr hp
    have he : 2 * (1 / (q : ℝ)) ≤ (k.choose (j+1) : ℝ) / v.choose (j+1) := by
      field_simp
      have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
      push_cast at hl'
      linarith
    rw [term, mul_left_comm 2, codegreeTerm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [sq, mul_div_assoc, mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [he, le_max_right (0:ℝ)
      ((k.choose (j+1) : ℝ) / v.choose (j+1) - 1/q)]
  · apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    intro j _ _
    unfold codegreeTerm
    positivity

end Furedi.Spectral
