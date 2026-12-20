module

public import Erdos643Exact.Ge7
public import Erdos643Exact.LossExact

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keep the ratio of disjoint completions when applying the crossing bound. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {l u p d L R a b r : ℝ}


theorem cross_sharp {e y : ℝ} (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : MaxDegree F X x) (hd : degree F x ≤ b*S X.card k)
    (hl : l*((X.card-1:ℕ):ℝ) ≤ ((k-1:ℕ):ℝ))
    (hu' : ((k-1:ℕ):ℝ) ≤ u*((X.card-1:ℕ):ℝ))
    (hr : P X.card k ≤ r*S X.card k) (hy : D X.card k ≤ y*S X.card k) (hab : e+l < b)
    (h₁ : r*y < (0.75-(((k-1:ℕ):ℝ)+0.5)*u)*(e+l)-0.75*(e+l)^2+l/4)
    (h₂ : r*y < (0.75-(((k-1:ℕ):ℝ)+0.5)*u)*b-0.75*b^2+l/4) :
    surplus X.card k F x < e := by
  let L := S X.card k - B X.card k
  let s := S X.card k
  let v := ((X.card-1:ℕ):ℝ)
  let d := degree F x
  have hs : 0 < s := S_pos (by omega)
  have hv : 0 < v := Nat.cast_pos.mpr (by omega)
  have he : v*L = ((k-1:ℕ):ℝ)*s := by
    have g := Local.incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ X.card-1 by omega)
    rw [show X.card-1-1=X.card-2 by omega,show k-1-1=k-2 by omega] at g
    unfold L
    rw [S_sub_B (by omega) (by omega)]
    exact g
  have lo : l*s ≤ L := by
    apply le_of_mul_le_mul_left _ hv
    unfold v at *
    linarith only [he,mul_le_mul_of_nonneg_right hl hs.le]
  have up : L ≤ u*s := by
    apply le_of_mul_le_mul_left _ hv
    unfold v at *
    linarith only [he,mul_le_mul_of_nonneg_right hu' hs.le]
  have hq : s-d ≤ (outside F x).card := by
    have g := degree_outside F x
    rw [hc,bound,Nat.cast_add] at g
    unfold s d S
    linarith only [g,Nat.cast_nonneg (α := ℝ) ((X.card-1)/k)]
  have eD : 0 < D X.card k := D_pos (by omega)
  have hp := P_pos (show 1 ≤ k by omega) (show k+1 ≤ X.card by omega)
  have nd : 0 ≤ d := Nat.cast_nonneg _
  have g := cross_upper hk hn hi hx hu hf hc hm
  have g' := cross_arith hs nd (Nat.cast_nonneg (α := ℝ) (k-1)) lo up (R := P X.card k*y)
    ((mul_le_mul_of_nonneg_right hq nd).trans (g.trans
      (by linarith only [mul_le_mul_of_nonneg_left hy hp.le])))
  by_contra! he'
  have he'' : e*s ≤ d-L := (le_div_iff₀ hs).mp he'
  have hy' : 0 ≤ y := nonneg_of_mul_nonneg_left (eD.le.trans hy) hs
  have hr' : P X.card k*y ≤ r*y*s := by linarith only [mul_le_mul_of_nonneg_right hr hy']
  exact cross_break hs (by linarith only [he'',lo] : (e+l)*s ≤ d) hd hab g' hr' h₁ h₂

end Furedi.Small

