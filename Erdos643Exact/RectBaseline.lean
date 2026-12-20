module

public import Erdos643Exact.RectCorrection

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The exact point baseline including the change in the floor term. -/

@[expose] public section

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

def rise (v : ℕ) : ℝ := ((v/4:ℕ):ℝ) - (((v-1)/4:ℕ):ℝ)
def rest (v : ℕ) (q : ℝ) : ℝ := q+3*((v/4:ℕ):ℝ)-v*rise v
def capPoint (v : ℕ) (q : ℝ) : ℝ := bound v 4 - q
noncomputable def adjust (v : ℕ) (q : ℝ) :=
  let u := rest v q
  min (3*(q-((v/4:ℕ):ℝ))/v*u) ((capPoint v q-u/v)*u/4)

lemma diff_degree (hn : 11 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hc : F.card = bound X.card 4) (hy : y ∈ X.erase x) :
    degree (outside F x) y-degree (holes X F x) y-rise (X.card-1) =
      (bound (X.card-1) 4:ℝ)-(outside F y).card := by
  obtain ⟨ne,hy'⟩ := mem_erase.mp hy
  rw [holes_deg ne]
  have g := star_filter_card (by decide : 2 ≤ 4) (by omega) hx hy'
  rw [ite_eq_right ne,add_zero] at g
  have h : F ∪ missing X 4 F x = star X 4 x ∪ outside F x := by
    ext A
    by_cases ha : A ∈ F
    · obtain ⟨hs,ca⟩ := mem_powersetCard.mp (hu ha)
      simp [ha,hs,ca,em]
    simp [ha]
  have d₁ : Disjoint F (missing X 4 F x) := disjoint_left.mpr fun _ ha hb =>
    (mem_missing.mp hb).2 ha
  have d₂ : Disjoint (star X 4 x) (outside F x) := disjoint_left.mpr fun _ ha hb =>
    (mem_outside.mp hb).2 (mem_star.mp ha).2.2
  have add (A B : Finset (Finset V)) (hd : Disjoint A B) :
      degree (A ∪ B) y = degree A y + degree B y := by
    rw [degree,filter_union,card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..)),
      Nat.cast_add]
    rfl
  have e := congrArg (fun G => degree G y) h
  rw [add _ _ d₁,add _ _ d₂] at e
  have eq := degree_outside F y
  rw [hc,bound,Nat.cast_add] at eq
  rw [rise,bound,Nat.cast_add,show X.card-1-1=X.card-2 by omega]
  change degree (star X 4 x) y = _ at g
  unfold B S at g
  linarith only [g,eq,e]

lemma correction_le (hn : 11 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hf : Admissible F) (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    correction (X.erase x) (outside F x) (holes X F x) ≤
      adjust (X.card-1) (outside F x).card := by
  have e (y : V) (hy : y ∈ X.erase x) := diff_degree hn hx hu hc hy
  have g := outside_eq (by decide) hx hu hc
  have eq : ((outside F x).card:ℝ) = (holes X F x).card + (((X.card-1)/4:ℕ):ℝ) := by
    rw [holes_card,g,Nat.cast_add]
  unfold adjust
  simp only [eq,add_sub_cancel_right]
  have p := offset_bound (Y := X.erase x) (by rw [card_erase_of_mem hx]; omega)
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

end Four
end Furedi.Small
