module

public import Erdos643Exact.LinkOrdinary

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sum of the one-point parts. -/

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

lemma one_star {i : V} (hu : G ⊆ Y.powersetCard 3) (he : UniqueExt G (Y \ U))
    (hi : i ∈ U) (h : ∀ A ∈ G, i ∈ A) :
    (part G U ∅).card = 0 ∧ ∑ j ∈ U, (part G U {j}).card ≤ (Y \ U).card/2 := by
  have f (D : Finset V) (e : i ∉ D) : part G U D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨ha,ad⟩ := mem_filter.mp ha
    exact e (ad ▸ mem_inter.mpr ⟨h A ha,hi⟩)
  rw [f ∅ (notMem_empty _),card_empty,sum_eq_single_of_mem i hi]
  · exact ⟨rfl,(Nat.le_div_iff_mul_le (by decide)).mpr (one_part hu he i).1⟩
  intro j _ ne
  rw [f _ (by simp [ne.symm]),card_empty]

lemma one_sum (hu : G ⊆ Y.powersetCard 3) (he : UniqueExt G (Y \ U)) (hm : Meeting G)
    (h : ∀ i ∈ U, ∃ A ∈ G, i ∉ A) :
    (∑ j ∈ U, (part G U {j}).card) ≤ U.card*3 ∧
    ((inside G U).Nonempty → (part G U ∅).card = 0 ∧ ∑ j ∈ U, (part G U {j}).card ≤ 9) := by
  have l (i : V) (hi : i ∈ U) : (part G U {i}).card ≤ 3 := by
    obtain ⟨A,ha,ia⟩ := h i hi
    exact ((one_part hu he i).2 A ha ia hm).trans
      ((card_le_card sdiff_subset).trans_eq (mem_powersetCard.mp (hu ha)).2)
  refine ⟨sum_le_card_nsmul _ _ _ l,?_⟩
  rintro ⟨T,ht⟩
  obtain ⟨ht,st⟩ := mem_inside.mp ht
  have g (A : Finset V) (ha : A ∈ G) : (A ∩ U).Nonempty :=
    (hm A ha T ht).mono (inter_subset_inter (Subset.refl _) st)
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro A ha
    exact (g _ (mem_filter.mp ha).1).ne_empty (mem_filter.mp ha).2
  rw [← sum_sdiff st]
  have e : ∑ j ∈ U \ T, (part G U {j}).card = 0 := by
    apply sum_eq_zero
    intro j hj
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    obtain ⟨y,hy⟩ := hm A ha T ht
    obtain ⟨ya,yt⟩ := mem_inter.mp hy
    have h : y ∈ A ∩ U := mem_inter.mpr ⟨ya,st yt⟩
    rw [eq,mem_singleton] at h
    exact (mem_sdiff.mp hj).2 (h ▸ yt)
  rw [e,zero_add]
  apply (sum_le_card_nsmul T _ 3 (fun j hj => l j (st hj))).trans
  rw [(mem_powersetCard.mp (hu ht)).2]
  decide

end Four
end Furedi.Small
