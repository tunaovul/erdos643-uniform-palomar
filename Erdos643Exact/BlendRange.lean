module

public import Erdos643Exact.RectFamily

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Endpoint certificate for the rectangular inequality. -/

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

def blendGap (v : ℕ) (g : ℝ) (a b z t : ℝ) :=
  drift v t-rate v a*blendAt v g t-cost v b z t

def bend (v : ℕ) (g : ℝ) (a b z : ℝ) :=
  ((v-4).choose 3:ℝ)/N v 3+
    rate v a*((1-2*g)*3/(v:ℝ)-g^2*(1+1/(v:ℝ)))-
    (z/N v 4+b/z/N v 3)/2

lemma blendGap_id (v : ℕ) (g : ℝ) (a b z t l u : ℝ) :
    (u-l)*blendGap v g a b z t =
      (u-t)*blendGap v g a b z l+(t-l)*blendGap v g a b z u+
      (u-l)*(t-l)*(u-t)*bend v g a b z := by
  simp only [blendGap,drift,blendAt,rest,capPoint,cost,Rect.mass,
    bend]
  ring

structure BlendRow (v : ℕ) (g : ℝ) (a b z l u : ℝ) : Prop where
  param : 2*g ≤ 1
  lo : 0 ≤ a
  hi : a ≤ 1
  norm1 : a^2*first v ≤ b
  norm2 : second v ≤ b
  pos : 0 < z
  concave : 0 ≤ bend v g a b z
  start : 0 < blendGap v g a b z l
  finish : 0 < blendGap v g a b z u

lemma BlendRow.exclude (h : BlendRow v g a b z l u) (hl : l ≤ t) (hu : t ≤ u)
    (e : drift v t ≤ rate v a*blendAt v g t+cost v b z t) : False := by
  have h₂ : blendGap v g a b z t ≤ 0 := by
    unfold blendGap
    linarith only [e]
  rcases hl.eq_or_lt with f|f
  · subst t; exact h₂.not_gt h.start
  have d := sub_pos.mpr (f.trans_le hu)
  have g₀ := sub_pos.mpr f
  have g' := sub_nonneg.mpr hu
  linarith only [blendGap_id v g a b z t l u,mul_nonpos_of_nonneg_of_nonpos d.le h₂,
    mul_nonneg g' h.start.le,mul_pos g₀ h.finish,
    mul_nonneg (mul_nonneg (mul_pos d g₀).le g') h.concave]


variable {Q L : ℕ}
def Band (v L Q : ℕ) := ∃ (g a b z : ℝ), BlendRow v g a b z L Q

lemma band_reduce (hn : 11 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (h : Band (X.card-1) L Q) (hq : (outside F x).card ≤ Q) :
    (outside F x).card < L := by
  obtain ⟨j,a,b,z,h⟩ := h
  by_contra! g
  exact h.exclude (Nat.cast_le.mpr g) (Nat.cast_le.mpr hq)
    (rect_blend h.param hn hi hx hu hf hc hm h.hi h.norm1 h.norm2 h.pos)

end Four
end Furedi.Small

