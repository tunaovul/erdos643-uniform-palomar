module

public import Erdos643Exact.RectBaseline

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A necessary numerical inequality on the number of outside edges. -/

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

def rate (v : ℕ) (a : ℝ) := (1-a)*((v-4-1).choose 2:ℝ)/Spectral.B v 3

def drift (v : ℕ) (q : ℝ) :=
  q*((v-4).choose 3:ℝ)-v.choose 7-
    q*((v-4).choose 3:ℝ)*((q-((v/4:ℕ):ℝ))/N v 3)

def cost (v : ℕ) (b z q : ℝ) :=
  (z*mass v 4 q+b/z*mass v 3 (q-((v/4:ℕ):ℝ)))/2

lemma rect_criterion (hn : 11 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hf : Admissible F) (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (ha : a ≤ 1) (he : a^2*first (X.card-1) ≤ b) (he' : second (X.card-1) ≤ b)
    (hz : 0 < z) :
    let v := X.card-1
    let q := ((outside F x).card:ℝ)
    drift v q ≤ rate v a*adjust v q+cost v b z q := by
  intro v q
  let m := ((holes X F x).card:ℝ)
  let t := lost (outside F x) (holes X F x)
  let d := ((v-4).choose 3:ℝ)
  let c := correction (X.erase x) (outside F x) (holes X F x)
  have cy := card_erase_of_mem hx
  have h := cross (by rw [cy]; omega : 9 ≤ (X.erase x).card) (holes_sub X F x)
    (outside_sub hu) (a := a) (b := b) (by rwa [cy]) (by rwa [cy])
  unfold avg at h
  rw [cy] at h
  change (t-q*d*(m/N v 3)-rate v a*c)^2 ≤ mass v 4 q*(b*mass v 3 m) at h
  have u : 0 ≤ mass v 4 q := by
    have e := (constant_split (by rw [cy]; omega : 4 ≤ (X.erase x).card) (outside_sub hu)).1
    rw [cy] at e
    unfold Rect.mass v q
    linarith only [e,dot_nonneg (X.erase x |>.powersetCard 4)
      (centered (X.erase x) 4 (outside F x))]
  have u' : 0 ≤ mass v 3 m := by
    have e := (constant_split (by rw [cy]; omega : 3 ≤ (X.erase x).card) (holes_sub X F x)).1
    rw [cy] at e
    unfold Rect.mass v m
    linarith only [e,dot_nonneg (X.erase x |>.powersetCard 3)
      (centered (X.erase x) 3 (holes X F x))]
  have pb : 0 ≤ b := le_trans (by unfold second value; positivity) he'
  have pp : 0 ≤ rate v a := by
    have := sub_nonneg.mpr ha
    unfold rate Spectral.B
    positivity
  have h₁ : t-q*d*(m/N v 3)-rate v a*c ≤ (z*mass v 4 q+b/z*mass v 3 m)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply h.trans
    have e : z*(b/z) = b := mul_div_cancel₀ _ hz.ne'
    linarith only [sq_nonneg (z*mass v 4 q-b/z*mass v 3 m),
      congrArg (fun r => r*mass v 4 q*mass v 3 m) e]
  have e : q-((v/4:ℕ):ℝ) = m := by
    unfold q m v
    rw [holes_card,outside_eq (by decide) hx hu hc,Nat.cast_add,add_sub_cancel_right]
  have k : c ≤ adjust v q := correction_le hn hi hx hu hf hc hm
  have g : q*d ≤ (v.choose 7:ℝ)+t := holes_lost hx hu hf
  unfold drift cost
  rw [e]
  unfold d at *
  linarith only [h₁,g,mul_le_mul_of_nonneg_left k pp]

end Four
end Furedi.Small
