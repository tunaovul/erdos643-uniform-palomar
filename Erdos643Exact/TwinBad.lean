module

public import Erdos643Exact.TwinSide

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Charge bad edges on one side to missing edges avoiding the pair. -/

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

lemma twin_side (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (a : p ≠ x) (b : q ≠ x) :
    ((outside (outside F x) q).filter (p ∈ ·)).card ≤ (outside (good F x p) q).card +
      ((missing X 4 F x).filter (Disjoint ({p,q}:Finset V))).card := by
  let G := (outside (outside F x) q).filter (p ∈ ·)
  let P := fun A : Finset V => insert x (A.erase p) ∈ F
  rw [← card_filter_add_card_filter_not (s := G) P]
  apply Nat.add_le_add
  · apply card_le_card
    intro A ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    obtain ⟨ha,pa⟩ := mem_filter.mp ha
    obtain ⟨ha,qa⟩ := mem_outside.mp ha
    exact mem_outside.mpr ⟨mem_good.mpr ⟨ha,pa,e⟩,qa⟩
  have aux (A : Finset V) (ha : A ∈ G.filter fun A => ¬ P A) :
      A ∈ outside F x ∧ p ∈ A ∧ q ∉ A := by
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    obtain ⟨ha,pa⟩ := mem_filter.mp ha
    exact ⟨(mem_outside.mp ha).1,pa,(mem_outside.mp ha).2⟩
  apply card_le_card_of_injOn (fun A => insert x (A.erase p))
  · intro A ha
    obtain ⟨hh,pa,qa⟩ := aux _ ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (outside_sub hu hh)
    have xa := (mem_outside.mp hh).2
    refine mem_filter.mpr ⟨mem_missing.mpr ⟨mem_star.mpr ⟨insert_subset hx
      ((erase_subset ..).trans (sa.trans (erase_subset ..))),?_,mem_insert_self ..⟩,
      (mem_filter.mp ha).2⟩,?_⟩
    · rw [card_insert_of_notMem (by simp [xa]),card_erase_of_mem pa,ca]
    simp [a.symm,b.symm,qa]
  intro A ha B hb eq
  have e := congrArg (fun Z : Finset V => insert p (Z.erase x)) eq
  obtain ⟨ha,pa,_⟩ := aux _ ha
  obtain ⟨hb,pb,_⟩ := aux _ hb
  simpa [(mem_outside.mp ha).2,(mem_outside.mp hb).2,insert_erase pa,insert_erase pb] using e

end Four
end Furedi.Small
