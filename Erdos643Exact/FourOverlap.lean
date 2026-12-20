module

public import Erdos643Exact.Ge5

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Discount intersecting partners in the excess count. -/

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

def loadCount (X : Finset V) (F : Finset (Finset V)) (x : V) :=
  ∑ W ∈ (X.erase x).powersetCard 7, ((inside (outside F x) W).card-1)

lemma load_le (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F) :
    loadCount X F x ≤ ∑ A ∈ missing X 4 F x, ((outside F x).filter (Disjoint A)).card := by
  let M := missing X 4 F x
  let G := outside F x
  let U := (X.erase x).powersetCard 7
  have h (W : Finset V) (hw : W ∈ U) :
      (inside G W).card-1 ≤ (M.bipartiteBelow (partnerIn x G) W).card := by
    let Z := insert x W
    let P := fun A => Z \ A ∈ F
    let L := inside G W
    obtain ⟨sw,cw⟩ := mem_powersetCard.mp hw
    obtain ⟨sw,nw⟩ := subset_erase.mp sw
    have az {A} (ha : A ∈ L) : A ⊆ Z := (mem_inside.mp ha).2.trans (subset_insert ..)
    have one : (L.filter P).card ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha,aa⟩ := mem_filter.mp ha
      obtain ⟨hb,bb⟩ := mem_filter.mp hb
      obtain ⟨fa,xa⟩ := mem_outside.mp (mem_inside.mp ha).1
      obtain ⟨fb,xb⟩ := mem_outside.mp (mem_inside.mp hb).1
      exact (hf.split_unique fa fb ⟨az ha,aa⟩ ⟨az hb,bb⟩).resolve_right fun e =>
        xa (e.symm ▸ mem_sdiff.mpr ⟨mem_insert_self ..,xb⟩)
    apply le_trans (b := (L.filter fun A => ¬ P A).card)
    · change L.card-1 ≤ _
      have := card_filter_add_card_filter_not (s := L) P
      omega
    apply card_le_card_of_injOn (Z \ ·)
    · intro A ha
      obtain ⟨ha,pa⟩ := mem_filter.mp ha
      have ca := (mem_powersetCard.mp (outside_sub hu (mem_inside.mp ha).1)).2
      have cz : Z.card = 8 := by unfold Z; rw [card_insert_of_notMem nw,cw]
      refine mem_filter.mpr ⟨mem_missing.mpr ⟨mem_star.mpr ⟨sdiff_subset.trans
        (insert_subset hx sw),by rw [card_sdiff_of_subset (az ha),ca,cz],
        mem_sdiff.mpr ⟨mem_insert_self ..,(mem_outside.mp (mem_inside.mp ha).1).2⟩⟩,pa⟩,
        sdiff_subset,?_⟩
      rw [show insert x W = Z from rfl,flip_eq (az ha)]
      exact (mem_inside.mp ha).1
    intro A ha B hb e
    exact (flip_eq (az (mem_filter.mp ha).1)).symm.trans
      ((congrArg (Z \ ·) e).trans (flip_eq (az (mem_filter.mp hb).1)))
  apply (sum_le_sum h).trans
  rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  apply sum_le_sum
  intro A _
  apply card_le_card_of_injOn (fun W => insert x W \ A)
  · intro W hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2.2,disjoint_left.mpr fun i ia h => (mem_sdiff.mp h).2 ia⟩
  intro W hw Z hz e
  obtain ⟨hw,aw,_⟩ := mem_filter.mp hw
  obtain ⟨hz,az,_⟩ := mem_filter.mp hz
  have ne := sdiff_inj aw az e
  simpa [(subset_erase.mp (mem_powersetCard.mp hw).1).2,
    (subset_erase.mp (mem_powersetCard.mp hz).1).2] using congrArg (fun B => B.erase x) ne

end Four
end Furedi.Small
