module

public import Erdos643Exact.FiberSeven

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keep the two contributions from each ordered missing pair together. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

def partnerCost (X : Finset V) (F : Finset (Finset V)) (x : V) (r : ℕ) :=
  ∑ p ∈ narrow (missing X 5 F x) r, (((X.erase x).powersetCard (2*5-1)).filter
    (fun W => partnerIn x (outside F x) p.1 W ∧ partnerIn x (outside F x) p.2 W)).card

lemma partner_cost (hn : 18 ≤ X.card) (hu : F ⊆ X.powersetCard 5)
    (hf : Admissible F) (hs : SmallInter (outside F x) 3) :
    let m := (missing X 5 F x).card
    10*((X.card-11)*partnerCost X F x 2+3*partnerCost X F x 3) ≤
      m*(m-1)*(21*(X.card-8)) := by
  intro m
  have e : (missing X 5 F x).offDiag.card = m*(m-1) := by
    rw [offDiag_card,Nat.mul_sub,mul_one]
  rw [← e]
  unfold partnerCost narrow
  rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_card_nsmul
  intro p hp
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hp
  exact fiber_five ha hb hu hf ne hs hn

lemma charge_five (hn : 11 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (r : ℕ) :
    lowMass (outside F x) (X.card-10) r ≤
      2*((outside F x).card*(missing X 5 F x).card)+partnerCost X F x r := by
  let H := outside F x
  let M := missing X 5 F x
  let U := (X.erase x).powersetCard (2*5-1)
  have hk : 1 ≤ 5 := by omega
  have g := sum_le_sum (s := U) fun W hw => narrow_dual hx hu hf hw hk r
  rw [sum_add_distrib,← mul_sum,← narrow_count M r U (partnerIn x H)] at g
  have a := narrow_count H r U (· ⊆ ·)
  have e : (∑ p ∈ narrow H r, (U.filter (fun W => p.1 ⊆ W ∧ p.2 ⊆ W)).card) =
      ∑ p ∈ narrow H r, weight (X.card-2*5) (p.1 ∩ p.2).card := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp,hp',_⟩ := mem_narrow.mp hp
    have he := common_unions
      (show 2*5 ≤ (X.erase x).card by rw [card_erase_of_mem hx]; omega) hk
      (outside_sub hu hp) (outside_sub hu hp')
    rw [card_erase_of_mem hx,Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at he
    exact he
  rw [e,narrow_offDiag] at a
  unfold lowMass shortWeight
  apply a.le.trans
  apply g.trans
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (excess_inside hk hx hu hf)) le_rfl

end Furedi.Small
