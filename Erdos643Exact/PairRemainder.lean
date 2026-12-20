module

public import Erdos643Exact.PairSide

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Two exceptional triples leave at most one row missing both
of their common points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {r : ℝ} {K G : Finset (Finset V)}

lemma pair_remainder (hi : Meeting (common X 4 F y z)) (hw : w ∈ X)
    (hj : Cover (common X 4 F y z) w j) (hl : Cover (common X 4 F y z) w l)
    (hne : j ≠ l) (he : 2 ≤ (outside (common X 4 F y z) w).card) :
    ((col X 4 F w y ∩ col X 4 F w z).filter
      (fun A => ¬ (A ∩ {j,l}).Nonempty)).card ≤ 1 := by
  let G := outside (common X 4 F y z) w
  let K := col X 4 F w y ∩ col X 4 F w z
  let I : Finset V := {j,l}
  let R := G.image (· \ I)
  have e (T : Finset V) (ht : T ∈ G) : I ⊆ T ∧ (T \ I).card = 1 := by
    obtain ⟨ht,wt⟩ := mem_outside.mp ht
    have a : I ⊆ T := insert_subset ((hj T ht).resolve_left wt)
      (singleton_subset_iff.mpr ((hl T ht).resolve_left wt))
    exact ⟨a,by rw [card_sdiff_of_subset a,(mem_powersetCard.mp (mem_filter.mp ht).1).2]
                simp [I,hne]⟩
  have r : R.card = G.card := card_image_of_injOn
    (fun _ ha _ hb eq => Local.sdiff_inj (e _ ha).1 (e _ hb).1 eq)
  have g (A : Finset V) (ha : A ∈ K.filter (fun A => ¬ (A ∩ I).Nonempty)) :
      R = A.powersetCard 1 := by
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    apply eq_of_subset_of_card_le
    · intro U hu
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
      obtain ⟨p,hp⟩ := hit_common hi hw ht ha
      obtain ⟨pa,pt⟩ := mem_inter.mp hp
      have pi := mem_sdiff.mpr (show p ∈ T ∧ p ∉ I from ⟨pt,fun h => hd
        ⟨p,mem_inter.mpr ⟨pa,h⟩⟩⟩)
      refine mem_powersetCard.mpr ⟨?_,(e _ ht).2⟩
      intro q hq
      rwa [card_le_one.mp (e _ ht).2.le q hq p pi]
    rw [card_powersetCard,r,(mem_powersetCard.mp (mem_filter.mp
      (mem_inter.mp ha).1).1).2]
    simpa [G] using he
  apply card_le_one.mpr
  intro A ha B hb
  have eq := (g A ha).symm.trans (g B hb)
  ext p
  have e : {p} ∈ A.powersetCard 1 ↔ {p} ∈ B.powersetCard 1 := by rw [eq]
  simpa using e

end Weighted
end Furedi.Small
