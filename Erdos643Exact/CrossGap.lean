module

public import Erdos643Exact.SevenSpectral

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A quadratic sufficient condition for a degree gap. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {l u p d L R a b r : ℝ}

lemma cross_arith (hs : 0 < s) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hl : l*s ≤ L) (hu : L ≤ u*s)
    (h : (s-d)*d ≤ R*s+L*(p*d)+(d-L)*(s-(d-L))/4) :
    (0.75-(p+0.5)*u)*d*s-0.75*d^2+l*s^2/4 ≤ R*s := by
  linarith only [h,mul_le_mul_of_nonneg_right hl hs.le,
    mul_le_mul_of_nonneg_right hu (mul_nonneg (by positivity : 0 ≤ p+0.5) hd),
    sq_nonneg L]

lemma cross_break (hs : 0 < s) (ha : a*s ≤ d) (hb : d ≤ b*s) (_hab : a < b)
    (h : z*d*s-0.75*d^2+l*s^2/4 ≤ R*s) (hr : R ≤ r*s)
    (h₁ : r < z*a-0.75*a^2+l/4) (h₂ : r < z*b-0.75*b^2+l/4) : False := by
  have g : 0 < (z-0.75*(a+b))*d+(0.75*a*b+l/4-r)*s := by
    rcases le_total 0 (z-0.75*(a+b)) with g|g
    · linarith only [mul_lt_mul_of_pos_right h₁ hs,mul_le_mul_of_nonneg_left ha g]
    · linarith only [mul_lt_mul_of_pos_right h₂ hs,mul_le_mul_of_nonpos_left hb g]
  linarith only [h,mul_le_mul_of_nonneg_right hr hs.le,mul_pos g hs,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem cross_gap {e : ℝ} (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : MaxDegree F X x) (hd : degree F x ≤ b*S X.card k)
    (hl : l*((X.card-1:ℕ):ℝ) ≤ ((k-1:ℕ):ℝ))
    (hu' : ((k-1:ℕ):ℝ) ≤ u*((X.card-1:ℕ):ℝ))
    (hr : P X.card k ≤ r*S X.card k) (hab : e+l < b)
    (h₁ : r < (0.75-(((k-1:ℕ):ℝ)+0.5)*u)*(e+l)-0.75*(e+l)^2+l/4)
    (h₂ : r < (0.75-(((k-1:ℕ):ℝ)+0.5)*u)*b-0.75*b^2+l/4) :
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
  have eD : D X.card k ≤ s := Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le ..))
  have hp := P_pos (show 1 ≤ k by omega) (show k+1 ≤ X.card by omega)
  have nd : 0 ≤ d := Nat.cast_nonneg _
  have g := cross_upper hk hn hi hx hu hf hc hm
  have g' := cross_arith hs nd (Nat.cast_nonneg (α := ℝ) (k-1)) lo up (R := P X.card k)
    ((mul_le_mul_of_nonneg_right hq nd).trans (g.trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left eD hp.le) le_rfl) le_rfl)))
  by_contra! he'
  have he'' : e*s ≤ d-L := (le_div_iff₀ hs).mp he'
  exact cross_break hs (by linarith only [he'',lo] : (e+l)*s ≤ d) hd hab g' hr h₁ h₂

end Furedi.Small
