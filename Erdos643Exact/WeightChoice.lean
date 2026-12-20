module

public import Erdos643Exact.PeakData

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Local graph certificates and a symmetric choice of weights. -/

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

variable {G : Finset (Finset V)} {w u : ℕ}

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

variable {a t r L J A R b : ℝ}

structure Works (K : Finset (Finset V)) (a t r s J L R : ℝ) : Prop where
  base : a ≤ R
  square : ((pairs K).card:ℝ) ≤ R^2
  linear : ∀ i, t*degree K i ≤ R
  product : ∀ i j, i ≠ j → degree K i*degree K j ≤ r*R^2
  cost : s*K.card-L ≤ s*score (2*J/s) (pairs K).card R

def Affordable (K : Finset (Finset V)) (a t r s J L : ℝ) : Prop :=
  ∃ R, Works K a t r s J L R

lemma Affordable.mono (h : Affordable H a t r s J L) (hl : L ≤ b) :
    Affordable H a t r s J b := by
  obtain ⟨R,h⟩ := h
  exact ⟨R,{h with cost := (sub_le_sub_left hl _).trans h.cost}⟩

def selectWeight (K : Finset (Finset V)) (a t r s J L : ℝ) : ℝ := by
  classical
  exact if h : Affordable K a t r s J L then h.choose else a

lemma chosen (h : Affordable H a t r s J L) :
    Works H a t r s J L (selectWeight H a t r s J L) := by
  classical
  rw [selectWeight,dite_eq_left h]
  exact h.choose_spec

lemma empty_weight (ha : 0 < a) (hr : 0 ≤ r) :
    Affordable (∅ : Finset (Finset V)) a t r s J 0 := by
  refine ⟨a,le_rfl,?_,?_,?_,?_⟩
  · simpa [pairs] using sq_nonneg a
  · intro i
    simpa [degree] using (show 0 ≤ a from ha.le)
  · intro i j _
    simpa [degree] using mul_nonneg hr (sq_nonneg a)
  simp [Weighted.score,pairs]

lemma graph_weight (hs : 0 < s) (ha : 0 < a) (hr : 0 ≤ r)
    (hA : a*s ≤ A) (ht : ∀ i, t*degree H i*s ≤ A)
    (hp : ∀ i j, i ≠ j → degree H i*degree H j*s^2 ≤ r*A^2)
    (he : s*H.card-L ≤ s*score (2*J/s) (pairs H).card (rootDen (A/s) (pairs H).card)) :
    Affordable H a t r s J L := by
  have g : a ≤ A/s := (le_div_iff₀ hs).mpr hA
  have u : A/s ≤ rootDen (A/s) (pairs H).card := le_max_right ..
  refine ⟨_,g.trans u,?_,fun i => ((le_div_iff₀ hs).mpr (ht i)).trans u,?_,he⟩
  · exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left ..) _)
  intro i j ij
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.le.trans g) u 2) hr)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hs _)]
  exact hp i j ij

end Four
end Furedi.Small
