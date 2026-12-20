module

public import Erdos643Exact.CrossLinear

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Two endpoint comparisons for the linear crossing test. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a b u l d p v r R y : ℝ}

lemma quad_exclude (hs : 0 < s) (hl : 0 ≤ l)
    (hd : (s-d)*(l*d-u*s) ≤ r*s^2)
    (ha : a*s ≤ d) (hb : d ≤ b*s)
    (h₁ : r < (1-a)*(l*a-u)) (h₂ : r < (1-b)*(l*b-u)) : False := by
  have g : 0 < (l+u-l*(a+b))*d+(l*a*b-u-r)*s := by
    rcases le_total 0 (l+u-l*(a+b)) with g|g
    · linarith only [mul_lt_mul_of_pos_right h₁ hs,mul_le_mul_of_nonneg_left ha g]
    · linarith only [mul_lt_mul_of_pos_right h₂ hs,mul_le_mul_of_nonpos_left hb g]
  linarith only [hd,mul_pos g hs,mul_nonneg hl
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]

lemma linear_gap (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hl : 0 ≤ l) (h₀ : l*((X.card-1:ℕ):ℝ) ≤ ((X.card-1:ℕ):ℝ)-((k-1:ℕ):ℝ)^2)
    (hu' : ((k-1:ℕ):ℝ) ≤ u*((X.card-1:ℕ):ℝ))
    (hp : P X.card k ≤ R*S X.card k) (hy : D X.card k ≤ y*S X.card k)
    (hr : ((k-1:ℕ):ℝ) ≤ r*S X.card k)
    (ha : a*S X.card k ≤ degree F x) (hb : degree F x ≤ b*S X.card k)
    (h₁ : R*y+r < (1-a)*(l*a-u)) (h₂ : R*y+r < (1-b)*(l*b-u)) : False := by
  let v := ((X.card-1:ℕ):ℝ)
  let s := S X.card k
  let d := degree F x
  let p := ((k-1:ℕ):ℝ)
  have hs : 0 < s := S_pos (by omega)
  have hv : 0 < v := Nat.cast_pos.mpr (by omega)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hm : 0 ≤ s-d := sub_nonneg.mpr (degree_upper (by omega) hu hx)
  have hp' : 0 < P X.card k := P_pos (by omega) (by omega)
  have hy' := (D_pos (show 2*k ≤ X.card by omega)).le.trans hy
  have g : k*blocks X.card k ≤ v := by
    unfold v
    rw [Nat.cast_sub (by omega : 1 ≤ X.card),Nat.cast_one]
    exact blocks_mul (by omega)
  have h := cross_linear hk hn hi hx hu hf hc
  change (s-d)*((v-p*p)*d-p*s) ≤ v*P X.card k*D X.card k+p*k*blocks X.card k*s at h
  have h' : v*(l*d-u*s) ≤ (v-p*p)*d-p*s := by
    unfold p v
    linarith only [mul_le_mul_of_nonneg_right h₀ hd,mul_le_mul_of_nonneg_right hu' hs.le]
  apply quad_exclude hs hl _ ha hb h₁ h₂
  apply le_of_mul_le_mul_left _ hv
  change v*((s-d)*(l*d-u*s)) ≤ _
  have c := mul_le_mul hp hy (D_pos (by omega)).le (hp'.le.trans hp)
  have c' := mul_le_mul hr g (mul_nonneg (Nat.cast_nonneg _) (blocks_nonneg ..))
    ((Nat.cast_nonneg _).trans hr)
  unfold s p at *
  linarith only [h,mul_le_mul_of_nonneg_left h' hm,mul_le_mul_of_nonneg_left c hv.le,
    mul_le_mul_of_nonneg_right c' hs.le]

end Furedi.Small
