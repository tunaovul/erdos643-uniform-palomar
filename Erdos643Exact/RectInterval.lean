module

public import Erdos643Exact.RectCriterion

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A quadratic obstruction on an interval of outside sizes. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

open Rect
variable {a b c d e g l u z : ℝ}

variable {v : ℕ} {s t : ℝ}

def correctionAt (v : ℕ) (i : Bool) (t : ℝ) :=
  if i then 3*(t-((v/4:ℕ):ℝ))/v*rest v t
  else (capPoint v t-rest v t/v)*rest v t/4

def obstruction (v : ℕ) (i : Bool) (a b z t : ℝ) :=
  drift v t-rate v a*correctionAt v i t-cost v b z t

def curvature (v : ℕ) (i : Bool) (a b z : ℝ) :=
  ((v-4).choose 3:ℝ)/N v 3+
    rate v a*(if i then 3/(v:ℝ) else -(1+1/(v:ℝ))/4)-
    (z/N v 4+b/z/N v 3)/2

lemma obstruction_id (v : ℕ) (i : Bool) (a b z t l u : ℝ) :
    (u-l)*obstruction v i a b z t =
      (u-t)*obstruction v i a b z l+(t-l)*obstruction v i a b z u+
      (u-l)*(t-l)*(u-t)*curvature v i a b z := by
  cases i <;> simp only [obstruction,drift,correctionAt,rest,capPoint,cost,Rect.mass,
    curvature,ite_true,ite_false,Bool.false_eq_true] <;> ring

structure Row (v : ℕ) (i : Bool) (a b z l u : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1
  norm1 : a^2*first v ≤ b
  norm2 : second v ≤ b
  pos : 0 < z
  concave : 0 ≤ curvature v i a b z
  start : 0 < obstruction v i a b z l
  finish : 0 < obstruction v i a b z u

lemma Row.exclude {j : Bool} (h : Row v j a b z l u) (hl : l ≤ t) (hu : t ≤ u)
    (e : drift v t ≤ rate v a*adjust v t+cost v b z t) : False := by
  have p : 0 ≤ rate v a := by
    have := sub_nonneg.mpr h.hi
    unfold rate Spectral.B
    positivity
  have h₁ : adjust v t ≤ correctionAt v j t := by
    cases j
    · exact min_le_right _ _
    exact min_le_left _ _
  have h₂ : obstruction v j a b z t ≤ 0 := by
    unfold obstruction
    linarith only [e,mul_le_mul_of_nonneg_left h₁ p]
  rcases hl.eq_or_lt with f|f
  · subst t; exact h₂.not_gt h.start
  have d := sub_pos.mpr (f.trans_le hu)
  have g := sub_pos.mpr f
  have g' := sub_nonneg.mpr hu
  linarith only [obstruction_id v j a b z t l u,mul_nonpos_of_nonneg_of_nonpos d.le h₂,
    mul_nonneg g' h.start.le,mul_pos g h.finish,
    mul_nonneg (mul_nonneg (mul_pos d g).le g') h.concave]

end Four
end Furedi.Small
