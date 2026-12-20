module

public import Erdos643Exact.GraphRoot

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Loss certificates in arbitrary units. J is the half-coefficient. -/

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

structure Loss (b m h A R J L : ℝ) : Prop where
  pos : 4 < b
  floor : 0 < A
  denom : 0 < R
  den : A^2 ≤ R*(A-J)
  loss : 0 ≤ L
  quad : (R*b+m ≤ 0 ∨ (R*b+m)^2 ≤ 4*(b-4)*b*R*L) ∨
      (R+h ≤ 0 ∨ (R+h)^2 ≤ 4*R*L)
  slope : h ≤ 2*(L-J)
  large : (2*(L-J)-h)*(A+(L-J)) ≥ (L-J)^2 ∨
    ((b-4)*(A+(L-J))^2-m*(A+(L-J)) ≥ b*A^2 ∧
      (2*(L-J)-h)*(b*h-m) ≥ 4*(L-J)^2)

lemma Loss.score_le (hL : Loss b m h A R J L) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (he : (b-4)*d^2-m*d ≤ b*p) (he' : d^2-h*d ≤ p) :
    d-L ≤ score (2*J) p (rootDen A p) := by
  have hb := hL.pos
  have ha := hL.floor
  have hR := hL.denom
  unfold score rootDen
  rcases le_or_gt (Real.sqrt p) A with h'|h'
  · rw [max_eq_right h']
    apply le_trans (b := p/R)
    · rcases hL.quad with g|g
      · exact quad_cost (by linarith only [hb]) (by linarith only [hb]) hd hR hL.loss g he
      exact quad_cost (b := 1) (c := 1) (by norm_num) (by norm_num) hd hR hL.loss
        (by simpa using g) (by simpa using he')
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hL.den hp]
  rw [max_eq_left h'.le,← sq,Real.sq_sqrt hp]
  have a := ha.trans h'
  have e : p / Real.sqrt p = Real.sqrt p := by
    rw [div_eq_iff a.ne',← sq,Real.sq_sqrt hp]
  rw [e,div_self (Real.sqrt_pos.mp a).ne',mul_one]
  rcases le_total d (A+(L-J)) with g|g
  · linarith only [h',g]
  have f := chord_root (by linarith only [hb] : 0 < b) hL.slope g hL.large he he'
  linarith only [Real.le_sqrt_of_sq_le f]

lemma scale_loss (hs : 0 < s) (hL : Loss (2*u+1)
    ((2*u^2-2*u-1+(2*u+1)*e)*s) ((2*u-1+e)*s) A R J L)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (he : Envelope u e d p) :
    s*d-L ≤ s*score (2*J/s) p (rootDen (A/s) p) := by
  have f := hL.score_le (mul_nonneg hs.le hd) (mul_nonneg (sq_nonneg s) hp)
    (by linarith only [mul_le_mul_of_nonneg_left he.1 (sq_nonneg s)])
    (by linarith only [mul_le_mul_of_nonneg_left he.2 (sq_nonneg s)])
  have b : rootDen A (s^2*p) = s*rootDen (A/s) p := by
    rw [rootDen,rootDen,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le,
      mul_max_of_nonneg _ _ hs.le,mul_div_cancel₀ _ hs.ne']
  rw [b,score] at f
  have a := hL.floor
  have g : 0 < rootDen (A/s) p := lt_of_lt_of_le (div_pos a hs) (le_max_right ..)
  apply f.trans
  unfold score
  field_simp
  exact le_of_eq (by ring)

end Weighted
end Furedi.Small
