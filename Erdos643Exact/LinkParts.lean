module

public import Erdos643Exact.RectCaps

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Separate an intersecting link by its exact intersection with the exceptional set U. -/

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

variable {G : Finset (Finset V)} {w u : ℕ}

def part (G : Finset (Finset V)) (U D : Finset V) := G.filter fun A => A ∩ U = D

lemma pieces (G : Finset (Finset V)) (U : Finset V)
    (hu : G ⊆ Y.powersetCard 3) :
    G.card ≤ (part G U ∅).card + (∑ i ∈ U, (part G U {i}).card) +
      (∑ D ∈ U.powersetCard 2, (part G U D).card) + (inside G U).card := by
  let A := U.biUnion (fun i => part G U {i})
  let B := (U.powersetCard 2).biUnion (part G U)
  have h : G ⊆ part G U ∅ ∪ A ∪ B ∪ inside G U := by
    intro T ht
    have e := (mem_powersetCard.mp (hu ht)).2
    by_cases he : T ⊆ U
    · exact mem_union_right _ (mem_inside.mpr ⟨ht,he⟩)
    have d : (T ∩ U).card < 3 := by
      by_contra! h
      have g : T ∩ U = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact he (g ▸ (inter_subset_right (s₁ := T) (s₂ := U)))
    rcases show (T ∩ U).card = 0 ∨ (T ∩ U).card = 1 ∨ (T ∩ U).card = 2 by omega with a|a|a
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨ht,card_eq_zero.mp a⟩)))
    · obtain ⟨i,hi⟩ := card_eq_one.mp a
      have ih : i ∈ U := (mem_inter.mp (show i ∈ T ∩ U by rw [hi]; simp)).2
      exact mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_biUnion.mpr ⟨i,ih,mem_filter.mpr ⟨ht,hi⟩⟩)))
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨T ∩ U,mem_powersetCard.mpr ⟨inter_subset_right,a⟩,mem_filter.mpr ⟨ht,rfl⟩⟩))
  apply (card_le_card h).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_right
  apply (card_union_le ..).trans
  apply Nat.add_le_add _ card_biUnion_le
  exact (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)

lemma part_tail (hu : G ⊆ Y.powersetCard 3) (D U : Finset V) :
    tails (part G U D) D ⊆ (Y \ U).powersetCard (3-D.card) := by
  intro T ht
  obtain ⟨d,h⟩ := mem_tails.mp ht
  obtain ⟨h,e⟩ := mem_filter.mp h
  refine mem_powersetCard.mpr ⟨fun i it => mem_sdiff.mpr
    ⟨(mem_powersetCard.mp (hu h)).1 (mem_union_left _ it),?_⟩,
    tail_size ((filter_subset ..).trans hu) ht⟩
  exact fun iu => disjoint_left.mp d it (e ▸ mem_inter.mpr ⟨mem_union_left _ it,iu⟩)

lemma part_card (G : Finset (Finset V)) (U D : Finset V) :
    (tails (part G U D) D).card = (part G U D).card := by
  rw [card_tails,through,filter_true_of_mem]
  intro A ha
  have e := (mem_filter.mp ha).2
  exact e ▸ (inter_subset_left (s₁ := A) (s₂ := U))

end Four
end Furedi.Small
