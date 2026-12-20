module

public import Erdos643Exact.ScoreUpper

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Scalar lower bound in the two cases for the column weight. -/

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

variable {A B J P L c d m Z e u l g b₀ : ℝ}

lemma score_sqrt (hc : 0 < c) (hP : 0 ≤ P) (h : c^2*d^2-m*d ≤ P)
    (ha : 0 < a) (hs : a ≤ Real.sqrt P)
    (h₁ : m ≤ 2*c*Z) (h₂ : m*(a+Z) ≤ c*(2*a*Z+Z^2)) :
    c*d-Z ≤ Real.sqrt P := by
  let r := Real.sqrt P
  have hr : r^2 = P := Real.sq_sqrt hP
  have hp : 0 < r := ha.trans_le hs
  by_contra! he
  have he' : 0 < c*d-(r+Z) := by unfold r; linarith only [he]
  have hg : 0 < c*(c*d+(r+Z))-m := by
    linarith only [mul_pos hc he',mul_pos hc hp,h₁]
  have g : m*(r+Z) ≤ c*(2*r*Z+Z^2) := by
    change a ≤ r at hs
    linarith only [h₂,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h₁)]
  linarith only [g,mul_pos he' hg,mul_le_mul_of_nonneg_left h hc.le,
    congrArg (fun z => c*z) hr]

lemma score_lower (ha : 0 < a) (hA : a ≤ A) (hP : 0 ≤ P) (hc : 0 < c)
    (hB : 0 < B) (h : c^2*d^2-m*d ≤ P)
    (h₁ : m ≤ 2*c*(L-J/2)) (h₂ : m*(a+(L-J/2)) ≤ c*(2*a*(L-J/2)+(L-J/2)^2))
    (h₃ : A^2 ≤ B*(A-J/2)) (h₄ : (c*B+m)^2 ≤ 4*B*c^2*L) :
    c*d-L ≤ score J P (rootDen A P) := by
  have hp := ha.trans_le hA
  unfold score rootDen
  rcases le_or_gt (Real.sqrt P) A with h'|h'
  · rw [max_eq_right h']
    apply le_trans (b := P/B)
    · rw [le_div_iff₀ hB]
      apply le_of_mul_le_mul_left _ (show 0 < 4*c^2 by positivity)
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*c^2 by positivity),h₄,
        sq_nonneg (2*c^2*d-(c*B+m))]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₃ hP]
  rw [max_eq_left h'.le,← sq,Real.sq_sqrt hP]
  have hp' := hp.trans h'
  have hv : P / Real.sqrt P = Real.sqrt P := by
    rw [div_eq_iff hp'.ne',← sq,Real.sq_sqrt hP]
  rw [hv,div_self (by exact (Real.sqrt_pos.mp hp').ne'),mul_one]
  linarith only [score_sqrt hc hP h ha (hA.trans h'.le) h₁ h₂]

end Weighted
end Furedi.Small
