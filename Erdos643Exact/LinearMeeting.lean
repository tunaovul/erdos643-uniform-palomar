module

public import Erdos643Exact.Ge8

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An intersecting linear family has either a common point or at most i² members. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma linear_star (_hi : 2 ≤ i) (hu : H ⊆ X.powersetCard i)
    (hs : SmallInter H 1) (hx : x ∈ X) (ha : ∀ A ∈ H, x ∈ A) :
    H.card*(i-1) ≤ X.card-1 := by
  let G := tails H {x}
  have g : G ⊆ (X.erase x).powersetCard (i-1) := by
    intro T ht
    obtain ⟨d,h⟩ := mem_tails.mp ht
    exact mem_powersetCard.mpr ⟨subset_erase.mpr
      ⟨subset_union_left.trans (mem_powersetCard.mp (hu h)).1,
        disjoint_left.mp d.symm (mem_singleton_self _)⟩,by
      rw [tail_size hu ht,card_singleton]⟩
  have d : (G : Set (Finset V)).Pairwise Disjoint := by
    intro P hp Q hq ne
    obtain ⟨dp,p⟩ := mem_tails.mp hp
    obtain ⟨dq,q⟩ := mem_tails.mp hq
    have e : P ∪ {x} ≠ Q ∪ {x} := fun h => ne
      (partner_eq dp.symm dq.symm (by rwa [union_comm {x},union_comm {x}]))
    have h := hs p q e
    apply disjoint_left.mpr
    intro y yp yq
    have e' : x ≠ y := fun he => disjoint_left.mp dp yp (mem_singleton.mpr he.symm)
    have g : ({x,y} : Finset V) ⊆ (P ∪ {x}) ∩ (Q ∪ {x}) :=
      insert_subset (by simp) (singleton_subset_iff.mpr (by simp [yp,yq]))
    simpa [e'] using (card_le_card g).trans h
  have e : G.card = H.card := by
    rw [show G = tails H {x} from rfl,card_tails,through,filter_true_of_mem
      (fun A h => singleton_subset_iff.mpr (ha A h))]
  rw [← e,← card_matching_union g d,← card_erase_of_mem hx]
  exact card_le_card (biUnion_subset.mpr fun _ h => (mem_powersetCard.mp (g h)).1)

lemma linear_meet (hi : 2 ≤ i) (hu : H ⊆ X.powersetCard i)
    (hs : SmallInter H 1) (hm : Meeting H) :
    H.card ≤ max (i^2) ((X.card-1)/(i-1)) := by
  rcases H.eq_empty_or_nonempty with e|⟨A,ha⟩
  · simp [e]
  by_cases h : ∃ x ∈ X, ∀ B ∈ H, x ∈ B
  · obtain ⟨x,hx,g⟩ := h
    exact le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr (linear_star hi hu hs hx g))
      (le_max_right ..)
  push Not at h
  apply le_trans _ (le_max_left ..)
  have cover : H ⊆ A.biUnion (fun x => through H {x}) := by
    intro B hb
    obtain ⟨x,hx⟩ := hm A ha B hb
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_through.mpr
      ⟨hb,singleton_subset_iff.mpr (mem_inter.mp hx).2⟩⟩
  apply (card_le_card cover).trans
  rw [sq,← (mem_powersetCard.mp (hu ha)).2]
  apply card_biUnion_le_card_mul
  intro x hx
  obtain ⟨B,hb,xb⟩ := h x ((mem_powersetCard.mp (hu ha)).1 hx)
  have e : through H {x} ⊆ B.biUnion (fun y => through H {x,y}) := by
    intro C hc
    obtain ⟨hc,xc⟩ := mem_through.mp hc
    obtain ⟨y,hy⟩ := hm B hb C hc
    exact mem_biUnion.mpr ⟨y,(mem_inter.mp hy).1,mem_through.mpr
      ⟨hc,insert_subset (singleton_subset_iff.mp xc) (singleton_subset_iff.mpr (mem_inter.mp hy).2)⟩⟩
  apply (card_le_card e).trans
  rw [(mem_powersetCard.mp (hu ha)).2,← (mem_powersetCard.mp (hu hb)).2,← Nat.mul_one B.card]
  exact card_biUnion_le_card_mul _ _ _ fun y hy =>
    hs.unique (by simp [show x ≠ y by rintro rfl; contradiction])

end Furedi.Small
