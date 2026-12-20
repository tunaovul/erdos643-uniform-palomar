module

public import Erdos643Exact.TailRates

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A linear price in an upper bound for the largest column degree. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma low_quad (hu : 100 ≤ y) :
    (3*y*(2*y+1)+(2*y^2-2*y-1+(2*y+1)*0)*1)^2 ≤
      4*(2*y+1-4)*(2*y+1)*(3*y)*(36/25*y) := by
  have hy : 0 < y := by linarith
  have e : 0 ≤ 3*y*(2*y+1)+(2*y^2-2*y-1+(2*y+1)*0)*1 := by nlinarith
  apply le_trans (pow_le_pow_left₀ e
    (show _ ≤ 4*y*(2*y+1) by linarith) 2)
  linarith only [mul_le_mul_of_nonneg_right (show 16*(2*y+1) ≤
      4*(2*y+1-4)*3*(36/25) by linarith)
    (show 0 ≤ (2*y+1)*y^2 by positivity)]

lemma low_large (hu : 100 ≤ y) (hl : 102/100*y ≤ z) (hr : z ≤ 12/10*y) :
    ((2*y+1-4)*(5*y/2+z)^2-(2*y^2-2*y-1+(2*y+1)*0)*1*(5*y/2+z) ≥
        (2*y+1)*(5*y/2)^2 ∧
      (2*z-(2*y-1+0)*1)*((2*y+1)*((2*y-1+0)*1)-(2*y^2-2*y-1+(2*y+1)*0)*1)
        ≥ 4*z^2) := by
  have hy : 0 < y := by linarith
  have hz : 0 < z := by linarith
  constructor
  · have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ 7*y/2 by positivity) (show 7*y/2 ≤ 5*y/2+z by linarith) 2)
      (show 0 ≤ 2*y+1-4 by linarith)
    have f := mul_le_mul_of_nonneg_right (show 5*y/2+z ≤ 4*y by linarith)
      (show 0 ≤ 2*y^2-2*y-1 by nlinarith)
    linarith only [e,f,mul_le_mul_of_nonneg_right hu (sq_nonneg y),sq_nonneg y,hy]
  have a := mul_le_mul_of_nonneg_right (show 5 ≤ 2*z-(2*y-1) by linarith)
    (show 0 ≤ 2*y^2+2*y by positivity)
  linarith only [a,pow_le_pow_left₀ hz.le hr 2,hy,sq_nonneg y]

lemma far_low (hv : 199 ≤ x) (hu : 3*x/5 ≤ y) (ht : y ≤ x)
    (hm : max r z ≤ y) (hz : 0 ≤ z) :
    (farRates x a b c).fits r z (36/25*y) := by
  have hy : 0 < y := by linarith
  have h : 100 ≤ y := by linarith
  refine ⟨5*y/2,3*y,y,?_,?_,?_,hy.le,Or.inl ⟨hm,?_⟩⟩
  · dsimp [farRates]; linarith
  · dsimp [farRates]; linarith
  · dsimp [farRates]
    linarith only [mul_le_mul hm ((le_max_right ..).trans hm) hz hy.le]
  unfold Rates.test farRates
  dsimp only
  refine ⟨by linarith,by positivity,by positivity,?_,by positivity,
    Or.inl (Or.inr (low_quad h)),by linarith,Or.inr (low_large h (by linarith) (by linarith))⟩
  linarith only [mul_le_mul_of_nonneg_right hu hy.le]

end Furedi.Small.Four
