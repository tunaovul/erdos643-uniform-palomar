module

public import Erdos643Exact.LinkParts

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Links through one exceptional point are matchings, and through two
exceptional points they have at most one ordinary extension. -/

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

lemma two_part (hu : G ⊆ Y.powersetCard 3) (he : UniqueExt G (Y \ U))
    (hd : D.card = 2) : (part G U D).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  have h (T : Finset V) (ht : T ∈ part G U D) :
      ∃ i ∈ T ∩ (Y \ U), T.erase i = D := by
    obtain ⟨ht,e⟩ := mem_filter.mp ht
    obtain ⟨st,ct⟩ := mem_powersetCard.mp (hu ht)
    have d : D ⊆ T := e ▸ (inter_subset_left (s₁ := T) (s₂ := U))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (T \ D).card by rw [card_sdiff_of_subset d]; omega)
    obtain ⟨it,id⟩ := mem_sdiff.mp hi
    have iu : i ∉ U := fun h => id (e ▸ mem_inter.mpr ⟨it,h⟩)
    exact ⟨i,mem_inter.mpr ⟨it,mem_sdiff.mpr ⟨st it,iu⟩⟩,
      (eq_of_subset_of_card_le (subset_erase.mpr ⟨d,id⟩) (by rw [card_erase_of_mem it]; omega)).symm⟩
  obtain ⟨i,ia,ea⟩ := h _ ha
  obtain ⟨j,jb,eb⟩ := h _ hb
  have e := ea.trans eb.symm
  obtain rfl := he (mem_filter.mp ha).1 (mem_filter.mp hb).1 ia jb e
  simpa [insert_erase (mem_inter.mp ia).1,insert_erase (mem_inter.mp jb).1] using
    congrArg (insert i) e

lemma one_part (hu : G ⊆ Y.powersetCard 3) (he : UniqueExt G (Y \ U)) (i : V) :
    (part G U {i}).card*2 ≤ (Y \ U).card ∧
    ∀ T ∈ G, i ∉ T → Meeting G → (part G U {i}).card ≤ (T \ U).card := by
  let K := tails (part G U {i}) {i}
  have h : K ⊆ (Y \ U).powersetCard 2 := by simpa only [card_singleton] using part_tail hu {i} U
  have e := tails_sparse he (filter_subset ..) h (by decide)
  have d : (K : Set (Finset V)).Pairwise Disjoint := by
    intro A ha B hb ne
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (e ha hb ne)))
  rw [← part_card]
  constructor
  · rw [← card_matching_union h d]
    exact card_le_card (biUnion_subset.mpr fun _ ht => (mem_powersetCard.mp (h ht)).1)
  intro T ht it hm
  apply le_trans _ (Nat.le_of_eq (mul_one (T \ U).card))
  apply meet_bound (Z := T \ U)
  · intro A ha
    obtain ⟨a,ha'⟩ := hm T ht _ (mem_filter.mp (mem_tails.mp ha).2).1
    obtain ⟨at',aa⟩ := mem_inter.mp ha'
    have aA := (mem_union.mp aa).resolve_right (fun g => it ((mem_singleton.mp g) ▸ at'))
    exact ⟨a,mem_inter.mpr ⟨mem_sdiff.mpr ⟨at',
      (mem_sdiff.mp ((mem_powersetCard.mp (h ha)).1 aA)).2⟩,aA⟩⟩
  intro a _
  apply card_le_one.mpr
  intro A ha B hb
  by_contra ne
  exact disjoint_left.mp (d (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne)
    (mem_filter.mp ha).2 (mem_filter.mp hb).2

end Four
end Furedi.Small
