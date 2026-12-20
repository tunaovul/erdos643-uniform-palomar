module

public import Erdos643Exact.LinkOuter

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Apply the link bound at an ordinary point. -/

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

lemma outer_good (hn : 10 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (he : UniqueExt (outside F x) (X.erase x \ U)) (ha : a ∈ X.erase x \ U) :
    (good F x a).card ≤ outerCap U.card ((X.erase x \ U).card-1) +
      (inside (tails (good F x a) {a}) U).card := by
  let G := good F x a
  let K := tails G {a}
  have hs : G ⊆ outside F x := fun _ h => (mem_good.mp h).1
  have h : K ⊆ ((X.erase x).erase a).powersetCard 3 := by
    intro T ht
    obtain ⟨d,t⟩ := mem_tails.mp ht
    refine mem_powersetCard.mpr ⟨subset_erase.mpr
      ⟨subset_union_left.trans (mem_powersetCard.mp (outside_sub hu (hs t))).1,
        by simpa using d⟩,?_⟩
    rw [tail_size (hs.trans (outside_sub hu)) ht,card_singleton]
  have m : Meeting K := by
    intro A ha B hb
    obtain ⟨da,ha⟩ := mem_tails.mp ha
    obtain ⟨db,hb⟩ := mem_tails.mp hb
    have a' : a ∉ A := by simpa using da
    have b' : a ∉ B := by simpa using db
    simpa [a',b'] using good_meet (by decide) (by omega) hx hu hf ha hb
  have e : (X.erase x).erase a \ U = (X.erase x \ U).erase a := by
    ext; simp; tauto
  have t := outer_total (U := U) h (by rw [e]; exact tails_ordinary he hs a) m
  rw [e,card_erase_of_mem ha,show K = tails G {a} from rfl,card_tails,through,
    filter_true_of_mem (fun A h => singleton_subset_iff.mpr (mem_good.mp h).2.1)] at t
  exact t

lemma inner_good (hu : F ⊆ X.powersetCard 4) (he : UniqueExt (outside F x) W) (U : Finset V) :
    ∑ a ∈ W, (inside (tails (good F x a) {a}) U).card ≤ U.card.choose 3 := by
  let f := fun a => inside (tails (good F x a) {a}) U
  have e (a : V) (T : Finset V) (ht : T ∈ f a) :
      T ∪ {a} ∈ outside F x ∧ (T ∪ {a}).erase a = T ∧ a ∉ T := by
    obtain ⟨hd,h⟩ := mem_tails.mp (mem_inside.mp ht).1
    have d : a ∉ T := by simpa using hd
    exact ⟨(mem_good.mp h).1,by simp [d],d⟩
  have d : (W : Set V).PairwiseDisjoint f := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨h,u,-⟩ := e _ _ ht
    obtain ⟨g,v,-⟩ := e _ _ ht'
    exact ne (he h g (mem_inter.mpr ⟨by simp,ha⟩) (mem_inter.mpr ⟨by simp,hb⟩) (u.trans v.symm))
  rw [← card_biUnion d,← card_powersetCard]
  apply card_le_card
  intro T ht
  obtain ⟨a,_,ht⟩ := mem_biUnion.mp ht
  obtain ⟨h,u,-⟩ := e _ _ ht
  refine mem_powersetCard.mpr ⟨(mem_inside.mp ht).2,?_⟩
  conv_lhs => rw [← u,card_erase_of_mem (by simp),(mem_powersetCard.mp (outside_sub hu h)).2]

end Four
end Furedi.Small

