module

public import Erdos643Exact.WeightedBound
public import Mathlib.Analysis.Real.Sqrt

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A lower bound for the weighted contribution of a column. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

def rootDen (A P : ℝ) := max (Real.sqrt P) A

lemma root_lower {A P c d H L : ℝ}
    (hA : 0 < A) (hP : 0 ≤ P) (hc : 0 < c)
    (hd : 0 ≤ d) (hL : 0 ≤ L)
    (h : c^2*d^2-H*d ≤ P) (h₁ : H ≤ c*L) (h₂ : (c*A+H)^2 ≤ 4*A*c^2*L) :
    c*d-L ≤ P/rootDen A P := by
  have he : (Real.sqrt P)^2 = P := Real.sq_sqrt hP
  have hp : 0 < rootDen A P := lt_of_lt_of_le hA (le_max_right ..)
  rw [le_div_iff₀ hp]
  unfold rootDen
  rcases le_or_gt (Real.sqrt P) A with e|e
  · rw [max_eq_right e]
    apply le_of_mul_le_mul_left _ (show 0 < 4*c^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*c^2 by positivity),h₂,
      sq_nonneg (2*c^2*d-(c*A+H))]
  · rw [max_eq_left e.le]
    apply le_trans (b := Real.sqrt P*Real.sqrt P) _ (by rw [← sq,he])
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    by_contra! h'
    have g : 0 < c*d-L := (Real.sqrt_nonneg P).trans_lt h'
    linarith only [he,h,mul_le_mul_of_nonneg_right h₁ hd,
      mul_nonneg hL g.le,pow_lt_pow_left₀ h' (Real.sqrt_nonneg P) (by decide : 2 ≠ 0)]

end Weighted
end Furedi.Small
