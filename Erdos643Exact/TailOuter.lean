module

public import Erdos643Exact.TailPad

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The outer link terms leave room for the remaining triples. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma outer_poly (hw : 20 ≤ w) :
    (outerCap u (w-1):ℝ) ≤ (w:ℝ)/2+3*u+(u:ℝ)^2/2 := by
  have a : 2*outerCap u (w-1) ≤ w + 6*u+2*u.choose 2 := by
    unfold outerCap
    dsimp only
    omega
  have g := Nat.cast_le (α := ℝ) |>.mpr a
  push_cast at g
  linarith only [g,bin2 u,Nat.cast_nonneg (α := ℝ) u]

lemma outer_terms (hv : 199 ≤ x) (hu : 2 ≤ y) (ht : 100*y ≤ 32*x) (hw : z = x-y) (gap : y ≤ 19 ∨ 20 ≤ y) :
    z*(z/2+3*y+y^2/2)+5*y^3/6 + 246/1000*(y*x^2) <
      ((x-6)^3-(x-6-y)^3)/4 := by
  have hy : 0 < y := by linarith
  have hx : 0 < x := by linarith
  have hz : 0 < z := by linarith
  have pos : 0 < y*x^2 := by positivity
  have a : z^2 ≤ x^2 := by nlinarith
  have c : 3*z*y ≤ 16/1000*(y*x^2) := by
    linarith only [mul_le_mul_of_nonneg_right (show 199*z ≤ x^2 by nlinarith)
      hy.le, pos]
  obtain ⟨l,s⟩ := cubic_pad hv hy.le ht
  rcases gap.symm with e|e
  · have q : z*y ≤ 218/1000*x^2 := by
      rw [hw]
      nlinarith only [sq_nonneg x,mul_nonneg (sub_nonneg.mpr ht)
        (show 0 ≤ 68*x-100*y by linarith)]
    have r : y^2 ≤ 103/1000*x^2 := by
      nlinarith only [sq_nonneg x,pow_le_pow_left₀ (by positivity) ht 2]
    linarith only [l,a,c,mul_le_mul_of_nonneg_right e (sq_nonneg x),
      mul_le_mul_of_nonneg_right q hy.le,mul_le_mul_of_nonneg_right r hy.le,pos]
  have q : z*y ≤ 11/100*x^2 := by nlinarith
  have r : y^2 ≤ 12/1000*x^2 := by nlinarith
  have l' := s e
  linarith only [l',a,c,mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    mul_le_mul_of_nonneg_right q hy.le,mul_le_mul_of_nonneg_right r hy.le,pos]

end Furedi.Small.Four
