module

public import Erdos643Exact.RectGap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Scale only the point projection of the centred triple indicator. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral.Rect
variable {V : Type*} [DecidableEq V] {X A I : Finset V} {F H S T : Finset (Finset V)}
    {f g : Finset V → ℝ} {k l i j n : ℕ} {x : V} {a b c d : ℝ}

lemma adj_points {w : V → ℝ} (hk : 0 < k) (ha : A ∈ X.powersetCard l) (hw : ∑ i ∈ X, w i = 0) :
    adj (X.powersetCard k) (pointSum w) A =
      -((X.card-l-1).choose (k-1):ℝ) * pointSum w A := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  rw [adj, disjoint_slice, sum_pointSum_slice hk, card_sdiff_of_subset hs,hc,
    sum_sdiff_eq_sub hs,hw,S,pointSum]
  ring

lemma square_points {w : V → ℝ} (ha : A ∈ X.powersetCard 3) (hw : ∑ i ∈ X, w i = 0) :
    square X 3 4 (pointSum w) A = first X.card * pointSum w A := by
  have h : square X 3 4 (pointSum w) A =
      -((X.card-4-1).choose 2:ℝ)*adj (X.powersetCard 4) (pointSum w) A := by
    unfold square
    unfold adj
    rw [mul_sum]
    exact sum_congr rfl fun B hb => adj_points (by decide) (mem_filter.mp hb).1 hw
  rw [h,adj_points (by decide) ha hw,first,value]
  ring

def filtered (X : Finset V) (F : Finset (Finset V)) (a : ℝ) (A : Finset V) :=
  adj (X.powersetCard 3) (residual X 3 F) A+
    a*adj (X.powersetCard 3) (pointSum (coeff X 3 F)) A

lemma filtered_norm (hn : 9 ≤ X.card) (hu : F ⊆ X.powersetCard 3)
    (he : a^2*first X.card ≤ b) (he' : second X.card ≤ b) :
    dot (X.powersetCard 4) (filtered X F a) (filtered X F a) ≤
      b*dot (X.powersetCard 3) (centered X 3 F) (centered X 3 F) := by
  let T := X.powersetCard 3
  let R := X.powersetCard 4
  let u := residual X 3 F
  let w := pointSum (coeff X 3 F)
  have hv : Vanish X 3 2 u := residual_vanish (by decide) (by omega) hu
  have hs := coeff_sum (by omega) hu
  have h (f : Finset V → ℝ) : dot R (adj T w) (adj T f) = first X.card*dot T w f := by
    unfold R T
    rw [← square_adj]
    exact dot_scale (fun A ha => square_points ha hs) f
  have e : dot R (adj T w) (adj T u) = 0 := by
    rw [h,Vanish_ortho hv _,mul_zero]
  have g : dot T (centered X 3 F) (centered X 3 F) = dot T u u + dot T w w := by
    rw [(projection_split (by decide) (by omega) hu).1,dot_pointSum_self (by decide) (by omega) hs]
    rfl
  have e' : dot R (filtered X F a) (filtered X F a) = dot R (adj T u) (adj T u)+
      2*a*dot R (adj T w) (adj T u)+a^2*dot R (adj T w) (adj T w) := by
    unfold dot
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    unfold filtered T u w
    ring
  rw [e',e,h,g]
  have l : dot R (adj T u) (adj T u) ≤ b*dot T u u :=
    (second_bound hn hv).trans (mul_le_mul_of_nonneg_right he' (dot_nonneg ..))
  linarith only [l,mul_le_mul_of_nonneg_right he (dot_nonneg T w)]

end Furedi.Spectral.Rect
