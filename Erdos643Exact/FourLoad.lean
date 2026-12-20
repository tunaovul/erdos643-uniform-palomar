module

public import Erdos643Exact.FourSaving

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keep the load term explicit in both union and collision counts. -/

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

lemma union_load (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) :
    (outside F x).card*(X.card-1-4).choose 3 ≤
      (X.card-1).choose 7 + loadCount X F x := by
  let G := outside F x
  let U := (X.erase x).powersetCard 7
  have g : ∀ A ∈ G, (U.filter (A ⊆ ·)).card = (X.card-1-4).choose 3 := by
    intro A ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (outside_sub hu ha)
    rw [show U = (X.erase x).powersetCard 7 from rfl,card_filter_powersetCard_subset _ _ _ hs (by omega),
      card_erase_of_mem hx,hc]
  have h : (∑ A ∈ G, (U.filter (A ⊆ ·)).card) = ∑ W ∈ U, (G.filter (· ⊆ W)).card := by
    simp_rw [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [sum_congr rfl g,sum_const,smul_eq_mul] at h
  have e : (X.card-1).choose 7 = ∑ _ ∈ U, 1 := by
    rw [sum_const,smul_eq_mul,mul_one,show U = (X.erase x).powersetCard 7 from rfl,
      card_powersetCard,card_erase_of_mem hx]
  rw [h,e,loadCount,← sum_add_distrib]
  apply sum_le_sum
  intro W _
  change (inside G W).card ≤ 1+((inside G W).card-1)
  omega

lemma two_load (hn : 9 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hf : Admissible F) (hs : SmallInter (outside F x) 2) :
    lowMass (outside F x) (X.card-8) 2 ≤
      2*loadCount X F x+(missing X 4 F x).card*((missing X 4 F x).card-1) := by
  let H := outside F x
  let m := (missing X 4 F x).card
  let M := missing X 4 F x
  let U := (X.erase x).powersetCard (2*4-1)
  have hk : 1 ≤ 4 := by omega
  have g := sum_le_sum (s := U) fun W hw => narrow_dual hx hu hf hw hk 2
  rw [sum_add_distrib,← mul_sum,← narrow_count M 2 U (partnerIn x H)] at g
  have a := narrow_count H 2 U (· ⊆ ·)
  have e : (∑ p ∈ narrow H 2, (U.filter (fun W => p.1 ⊆ W ∧ p.2 ⊆ W)).card) =
      ∑ p ∈ narrow H 2, weight (X.card-2*4) (p.1 ∩ p.2).card := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp,hp',_⟩ := mem_narrow.mp hp
    have he := common_unions
      (show 2*4 ≤ (X.erase x).card by rw [card_erase_of_mem hx]; omega) hk
      (outside_sub hu hp) (outside_sub hu hp')
    rw [card_erase_of_mem hx,Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at he
    exact he
  rw [e,narrow_offDiag] at a
  unfold lowMass shortWeight
  apply a.le.trans
  apply g.trans
  apply Nat.add_le_add le_rfl
  have hl : (narrow M 2).card ≤ m*(m-1) := by
    apply (card_le_card (filter_subset ..)).trans
    rw [offDiag_card,Nat.mul_sub,mul_one]
  apply le_trans _ hl
  rw [← mul_one (narrow M 2).card]
  apply sum_le_card_nsmul
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_narrow.mp hp
  exact short_fiber h₁ h₂ hu hf h₃ hs (by decide) (Or.inl (by decide)) h₄


end Four
end Furedi.Small
