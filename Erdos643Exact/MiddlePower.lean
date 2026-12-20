module

public import Erdos643Exact.LinkPower

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Normalized cost of the non-extension incidences. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

namespace Middle
variable {N w u : ℕ} {R D M b t y d e q B C Z I L P : ℝ}

lemma pure_scaled (hS : (N:ℝ)^4 ≤ 24*s) (hu : (u:ℝ) = y*N) :
    (u.choose 4:ℝ) ≤ y^4*s := by
  have h := choose_estimate u 4
  norm_num [Nat.factorial] at h
  rw [hu] at h
  linarith only [h,mul_le_mul_of_nonneg_left hS (show 0 ≤ y^4 by positivity)]

lemma mixed_scaled (hn : 102 ≤ N) (hS : (N:ℝ)^4 ≤ 24*s)
    (hu : (u:ℝ) = y*N) (hw : (w:ℝ) = (1-y)*N)
    (hy : 0 ≤ y) (hy' : y < 1) (hM : (w+1:ℝ)*M ≤ (u:ℝ)*N.choose 4)
    (pM : 0 ≤ M) : M ≤ y/(1-y)*s := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have g := choose_estimate N 4
  norm_num [Nat.factorial] at g
  have h : (N.choose 4:ℝ) ≤ s := by linarith only [hS,g]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hy')]
  apply le_of_mul_le_mul_right _ hp
  rw [hu,hw] at hM
  linarith only [hM,pM,mul_le_mul_of_nonneg_left h (show 0 ≤ y*N by positivity)]

lemma cost_line (hZ : Z < 1) (hy : 0 ≤ y) (hy' : y ≤ Z)
    (he : 1/(1-Z)+4*Z^2+Z^3 ≤ d+B) :
    y/(1-y)+5*y^4+(1-y)*(4*y^3+B) ≤ d*y+B := by
  have h := one_div_le_one_div_of_le (sub_pos.mpr hZ) (sub_le_sub_left hy' 1)
  have f : 1/(1-y)+4*y^2+y^3 ≤ d+B := by
    linarith only [he,h,pow_le_pow_left₀ hy hy' 2,pow_le_pow_left₀ hy hy' 3]
  rw [div_eq_mul_one_div y]
  linarith only [mul_le_mul_of_nonneg_left f hy]

end Middle
end Furedi.Small
