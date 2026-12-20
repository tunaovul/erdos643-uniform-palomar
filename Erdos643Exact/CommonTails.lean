module

public import Erdos643Exact.ShortDual

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Multiple common completions must meet, and their intersections
are smaller than the original maximum by the size of the fixed difference. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}


def completions (H : Finset (Finset V)) (A B : Finset V) :=
  tails H (A \ B) ∩ tails H (B \ A)

lemma completions_info (ha : A ∈ missing X k F x)
    (hu : F ⊆ X.powersetCard k) (hi : (A ∩ B).card = i) :
    completions (outside F x) A B ⊆
      (X.erase x \ ((A \ B) ∪ (B \ A))).powersetCard i := by
  intro T ht
  obtain ⟨hta,htb⟩ := mem_inter.mp ht
  obtain ⟨da,ta⟩ := mem_tails.mp hta
  obtain ⟨db,_⟩ := mem_tails.mp htb
  refine mem_powersetCard.mpr ⟨fun t h => mem_sdiff.mpr ⟨?_,?_⟩,?_⟩
  · exact (mem_powersetCard.mp (outside_sub hu ta)).1 (mem_union_left _ h)
  · exact disjoint_left.mp (disjoint_union_right.mpr ⟨da,db⟩) h
  rw [tail_size (outside_sub hu) hta,card_sdiff,inter_comm B A,hi,(mem_star.mp (mem_missing.mp ha).1).2.1]
  have h := (card_le_card (inter_subset_left : A ∩ B ⊆ A)).trans_eq (mem_star.mp (mem_missing.mp ha).1).2.1
  omega

lemma completions_meet (ha : A ∈ missing X k F x) (hb : B ∈ missing X k F x)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ne : A ≠ B) :
    Meeting (completions (outside F x) A B) := by
  have ca := (mem_star.mp (mem_missing.mp ha).1).2.1
  have cb := (mem_star.mp (mem_missing.mp hb).1).2.1
  have d : (A \ B).Nonempty := sdiff_nonempty.mpr fun g =>
    ne (eq_of_subset_of_card_le g (by omega))
  intro T ht U hu'
  obtain ⟨hta,htb⟩ := mem_inter.mp ht
  obtain ⟨hua,hub⟩ := mem_inter.mp hu'
  obtain ⟨da,ta⟩ := mem_tails.mp hta
  obtain ⟨db,tb⟩ := mem_tails.mp htb
  obtain ⟨ea,ua⟩ := mem_tails.mp hua
  obtain ⟨eb,ub⟩ := mem_tails.mp hub
  have gt : T.Nonempty := by
    rw [← card_pos,tail_size (outside_sub hu) hta,card_sdiff,inter_comm B A,ca]
    have g : 0 < (A ∩ B).card := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨(mem_star.mp (mem_missing.mp ha).1).2.2,(mem_star.mp (mem_missing.mp hb).1).2.2⟩⟩
    have hh := card_le_card (inter_subset_left : A ∩ B ⊆ A)
    omega
  rw [union_comm] at ta tb ua ub
  exact not_disjoint_iff_nonempty_inter.mp (hf.common_completions d gt
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)
    (disjoint_union_right.mpr ⟨da,db⟩) (disjoint_union_right.mpr ⟨ea,eb⟩)
    (mem_outside.mp ta).1 (mem_outside.mp tb).1 (mem_outside.mp ua).1 (mem_outside.mp ub).1)

lemma tails_inter (hs : SmallInter H h) (ha : A ∈ tails H D) (hb : B ∈ tails H D)
    (ne : A ≠ B) : (A ∩ B).card + D.card ≤ h := by
  obtain ⟨da,a⟩ := mem_tails.mp ha
  obtain ⟨db,b⟩ := mem_tails.mp hb
  have e : A ∪ D ≠ B ∪ D := fun he => ne
    (partner_eq da.symm db.symm (by rwa [union_comm D,union_comm D]))
  rw [← card_union_of_disjoint (Disjoint.mono_left inter_subset_left da)]
  exact (card_le_card (union_subset (inter_subset_inter subset_union_left subset_union_left)
    (subset_inter subset_union_right subset_union_right))).trans (hs a b e)

end Furedi.Small
