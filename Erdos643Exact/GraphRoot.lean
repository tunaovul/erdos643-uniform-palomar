module

public import Erdos643Exact.GraphOutside

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A lower bound in the square-root regime from a line and
a concave quadratic. -/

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

variable {r : ℝ} {K G : Finset (Finset V)}

variable {u d p b c e m Z L J : ℝ}

variable {h A R : ℝ}

lemma chord_root (hb : 0 < b) (hh : h ≤ 2*Z) (hd : A+Z ≤ d)
    (hr : (2*Z-h)*(A+Z) ≥ Z^2 ∨
     ((b-4)*(A+Z)^2-m*(A+Z) ≥ b*A^2 ∧ (2*Z-h)*(b*h-m) ≥ 4*Z^2))
    (hp : (b-4)*d^2-m*d ≤ b*p) (hp' : d^2-h*d ≤ p) :
    (d-Z)^2 ≤ p := by
  have ps := sub_nonneg.mpr hh
  by_cases e : Z^2 ≤ (2*Z-h)*d
  · linarith only [e,hp']
  have hl := mul_le_mul_of_nonneg_left hd ps
  rcases hr with h₁|⟨h₁,h₂⟩
  · exact (e (h₁.trans hl)).elim
  let x := b*h-m
  have hx : 4*d < x := by
    by_contra! g
    unfold x at g
    exact e (by linarith only [h₂,mul_le_mul_of_nonneg_left g ps])
  have f : 0 ≤ -4*(A+Z)^2+(2*b*Z-m)*(A+Z)-b*Z^2 := by linarith only [h₁]
  have g : 0 ≤ -4*(x/4)^2+(2*b*Z-m)*(x/4)-b*Z^2 := by
    unfold x
    linarith only [mul_le_mul_of_nonneg_left h₂ hb.le]
  have a := sub_nonneg.mpr hd
  have c : 0 < x/4-d := by linarith only [hx]
  have q : 0 ≤ -4*d^2+(2*b*Z-m)*d-b*Z^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < x/4-(A+Z) by linarith only [hd,hx])
    linarith only [mul_nonneg c.le f,mul_nonneg a g,
      mul_nonneg (mul_nonneg c.le a) (show 0 ≤ x/4-(A+Z) by linarith only [hd,hx])]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hp,q]

lemma quad_cost (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) (hR : 0 < R) (hl : 0 ≤ L)
    (he : R*b+m ≤ 0 ∨ (R*b+m)^2 ≤ 4*c*b*R*L)
    (hp : c*d^2-m*d ≤ b*p) : d-L ≤ p/R := by
  rw [le_div_iff₀ hR]
  rcases he with h|h
  · apply le_of_mul_le_mul_left _ hb
    linarith only [hp,mul_nonpos_of_nonpos_of_nonneg h hd,
      mul_nonneg hc.le (sq_nonneg d),mul_nonneg (mul_pos hb hR).le hl]
  apply le_of_mul_le_mul_left _ (show 0 < 4*c*b by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left hp hc.le,sq_nonneg (2*c*d-(R*b+m))]

end Weighted
end Furedi.Small
