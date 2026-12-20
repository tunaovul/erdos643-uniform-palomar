module

public import Erdos643Exact.RectInterval

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combine a degree variance bound and interval exclusions. -/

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

variable {Q L R : ℕ}

def FirstCap (n Q : ℕ) :=
  0 < budget n 4 ∧ ((bound (n-1) 4:ℝ)-(Q+1:ℝ))*budget n 4 < secondMin n 4

def Range (v L Q : ℕ) := ∃ (j : Bool) (a b z : ℝ), Row v j a b z L Q

lemma outside_cap (hn : 11 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (h : FirstCap X.card Q) : (outside F x).card ≤ Q := by
  have g := (variance_cap (by decide) (by omega) hi hx hu hf hc hm).1
  have h' := h.2.trans_le g
  have e := lt_of_mul_lt_mul_right h' h.1.le
  exact Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ) |>.mp (by rw [Nat.cast_succ]; linarith only [e]))

lemma range_reduce (hn : 11 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (h : Range (X.card-1) L Q) (hq : (outside F x).card ≤ Q) :
    (outside F x).card < L := by
  obtain ⟨j,a,b,z,h⟩ := h
  by_contra! g
  exact h.exclude (Nat.cast_le.mpr g) (Nat.cast_le.mpr hq)
    (rect_criterion hn hi hx hu hf hc hm h.hi h.norm1 h.norm2 h.pos)

end Four
end Furedi.Small
