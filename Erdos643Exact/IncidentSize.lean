module

public import Erdos643Exact.Pure

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Numerical estimates to pass from the incidence count to (8.3). -/

@[expose] public section

noncomputable section
namespace Furedi.Local
open Spectral
variable {p u v k : ℕ}

lemma fraction_choose (hu : u ≤ v) (hv : 0 < v) :
    (u.choose p : ℝ) ≤ ((u:ℝ)/v)^p * (v.choose p : ℝ) := by
  have h : (0:ℝ) < v := by exact_mod_cast hv
  apply compare_choose (by positivity)
  intro i _
  rcases le_or_gt i u with hi|hi
  · rw [Nat.cast_sub hi,Nat.cast_sub (hi.trans hu),div_mul_eq_mul_div,le_div_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu)
      (Nat.cast_nonneg (α := ℝ) i)]
  · rw [Nat.sub_eq_zero_of_le hi.le,Nat.cast_zero]
    positivity

lemma sparse_choose (hp : 3 ≤ p) (hv : 0 < v) (h : 100*u ≤ v) (hk : k*u ≤ v) :
    100 * k * u.choose p * v ≤ u * v.choose p := by
  let z : ℝ := u / (v:ℝ)
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have h₀ : 0 ≤ z := by unfold z; positivity
  have h₁ : z ≤ 1/100 := by
    rw [show z = (u:ℝ)/v from rfl,div_le_iff₀ hv']
    linarith only [(show 100 * (u:ℝ) ≤ v by exact_mod_cast h)]
  have h₂ : (k:ℝ) * z ≤ 1 := by
    rw [show z = (u:ℝ)/v from rfl,← mul_div_assoc,div_le_iff₀ hv',one_mul]
    exact_mod_cast hk
  have h₃ : 100 * (k:ℝ) * z^p ≤ z := by
    have h₄ := pow_le_pow_of_le_one h₀ (h₁.trans (by norm_num)) hp
    have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ h₀ zero_le_one) h₀
    linarith only [h₅,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℝ) k)]
  have h₄ := fraction_choose (p := p) (show u ≤ v by omega) hv
  have he : 100 * (k:ℝ) * (u.choose p : ℝ) ≤ z * v.choose p := by
    apply le_trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)
  unfold z at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hv'] at he
  exact_mod_cast he

lemma incidence_arithmetic {m g d : ℕ}
    (hk : 32 ≤ k) (hp : p = k-1) (hv : 1000*k ≤ v) (hy : 8*p*u ≤ v)
    (hu : 2*p*u*v.choose p ≤ 5*v*m)
    (hd : (v-u-p)*d ≤ u*v.choose p)
    (hg : p*m ≤ g+d+2*u.choose p*k) :
    (p*p-3)*m ≤ p*g := by
  have hv' : 0 < v := by omega
  have h := Nat.mul_le_mul_right u (show 100 ≤ 8*p by omega)
  have h' : k*u ≤ v := (Nat.mul_le_mul_right u (show k ≤ 8*p by omega)).trans hy
  have hh := sparse_choose (show 3 ≤ p by omega) hv' (h.trans hy) h'
  have h₁ : 3*p*d ≤ 8*m := by
    apply Nat.le_of_mul_le_mul_left _ hv'
    have hx : 15*v ≤ 16*(v-u-p) := by omega
    linarith only [Nat.mul_le_mul_right (p*d) hx,Nat.mul_le_mul_left (16*p) hd,hu]
  have h₂ : 6*p*u.choose p*k ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hv'
    linarith only [Nat.mul_le_mul_left p hh,hu,Nat.zero_le (v*m)]
  have h₃ := Nat.mul_le_mul_left p hg
  have h₄ : 3 ≤ p*p := (by decide : 3 ≤ 3*3).trans (Nat.mul_le_mul (by omega) (by omega))
  have he : (p*p-3)*m + 3*m = p*p*m := by rw [← Nat.add_mul,Nat.sub_add_cancel h₄]
  linarith only [h₁,h₂,h₃,he]

end Furedi.Local
