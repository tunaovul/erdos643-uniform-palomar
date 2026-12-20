module

public import Erdos643Exact.TraceMixed

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Split off the edges meeting the original trace and the edges avoiding W. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

lemma charge_trace (hu : F ⊆ X.powersetCard k) (x : V) (T : Finset V) :
    (outside F x).card ≤ (inside F (X \ T)).card +
      ∑ y ∈ T \ {x}, deg (outside F x) y := by
  let G := fun y => (outside F x).filter (y ∈ ·)
  have h : outside F x ⊆ inside F (X \ T) ∪ (T \ {x}).biUnion G := by
    intro A ha
    obtain ⟨fa,xa⟩ := mem_outside.mp ha
    by_cases e : (A ∩ T).Nonempty
    · obtain ⟨y,hy⟩ := e
      obtain ⟨ya,yt⟩ := mem_inter.mp hy
      have ne : y ≠ x := by rintro rfl; contradiction
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨yt,by simp [ne]⟩,
        mem_filter.mpr ⟨ha,ya⟩⟩)
    exact mem_union_left _ (mem_inside.mpr ⟨fa,fun i ia => mem_sdiff.mpr
      ⟨(mem_powersetCard.mp (hu fa)).1 ia,fun it => e ⟨i,mem_inter.mpr ⟨ia,it⟩⟩⟩⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

lemma nonext_count (hu : H ⊆ Y.powersetCard k) (hh : H ⊆ outside F x) (W : Finset V)
    (hb : (inside (outside F x) (Y \ W)).card ≤ (Y \ W).card.choose (k-1)) :
    (∑ a ∈ Y \ W, deg H a) ≤ (∑ a ∈ Y \ W, deg (mixed H W) a) +
      (Y \ W).card.choose (k-1)*k := by
  let G := inside H (Y \ W)
  have hg : G ⊆ (Y \ W).powersetCard k := fun _ ha =>
    mem_powersetCard.mpr ⟨(mem_inside.mp ha).2,(mem_powersetCard.mp (hu (mem_inside.mp ha).1)).2⟩
  have hc : G.card ≤ (Y \ W).card.choose (k-1) :=
    (card_le_card (filter_subset_filter _ hh)).trans hb
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)
  rw [← sum_degrees hg,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro A ha
  obtain ⟨ha,aa⟩ := mem_filter.mp ha
  by_cases e : (A ∩ W).Nonempty
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,e⟩,aa⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_inside.mpr ⟨ha,fun i ia => mem_sdiff.mpr
    ⟨(mem_powersetCard.mp (hu ha)).1 ia,fun iw => e ⟨i,mem_inter.mpr ⟨ia,iw⟩⟩⟩⟩,aa⟩)

end Furedi.Small
