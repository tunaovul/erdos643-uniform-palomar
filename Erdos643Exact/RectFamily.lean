module

public import Erdos643Exact.RectBlend

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rectangular inequality for a chosen coefficient g. -/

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

def blendAt (v : ℕ) (g q : ℝ) :=
  ((1-2*g)*(3*(q-((v/4:ℕ):ℝ))/v)+g^2*(capPoint v q-rest v q/v))*rest v q

lemma correction_blend (hg : 2*g ≤ 1) (hn : 11 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hf : Admissible F) (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    correction (X.erase x) (outside F x) (holes X F x) ≤
      blendAt (X.card-1) g (outside F x).card := by
  have e (y : V) (hy : y ∈ X.erase x) := diff_degree hn hx hu hc hy
  have g := outside_eq (by decide) hx hu hc
  have eq : ((outside F x).card:ℝ) = (holes X F x).card + (((X.card-1)/4:ℕ):ℝ) := by
    rw [holes_card,g,Nat.cast_add]
  unfold blendAt
  simp only [eq,add_sub_cancel_right]
  have p := offset_blend hg (Y := X.erase x) (by rw [card_erase_of_mem hx]; omega)
    (outside_sub hu) (holes_sub X F x) (d := capPoint (X.card-1) (outside F x).card)
    (l := rise (X.card-1)) (u := rest (X.card-1) (outside F x).card)
  rw [← eq]
  apply le_trans (p ?_ ?_)
  · rw [card_erase_of_mem hx]
  · intro y hy
    rw [e _ hy,capPoint]
    have h := hi y (mem_erase.mp hy).2 _ (outside_sub hu) (hf.mono (filter_subset ..))
    rw [card_erase_of_mem (mem_erase.mp hy).2] at h
    exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr h),by
      linarith only [hm _ (mem_erase.mp hy).2,degree_outside F y,degree_outside F x]⟩
  rw [card_erase_of_mem hx,rest]
  linarith only [eq]


lemma rect_blend (hg : 2*g ≤ 1) (hn : 11 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hf : Admissible F) (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (ha : a ≤ 1) (he : a^2*first (X.card-1) ≤ b) (he' : second (X.card-1) ≤ b)
    (hz : 0 < z) :
    let v := X.card-1
    let q := ((outside F x).card:ℝ)
    drift v q ≤ rate v a*blendAt v g q+cost v b z q := by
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
  have k : c ≤ blendAt v g q := correction_blend hg hn hi hx hu hf hc hm
  have g : q*d ≤ (v.choose 7:ℝ)+t := holes_lost hx hu hf
  unfold drift cost
  rw [e]
  unfold d at *
  linarith only [h₁,g,mul_le_mul_of_nonneg_left k pp]

end Four
end Furedi.Small

