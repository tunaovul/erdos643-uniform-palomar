module

public import Erdos643Exact.CommonLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Summing the missing-complement bound over unions. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma short_fiber (ha : A ∈ missing X k F x) (hb : B ∈ missing X k F x)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ne : A ≠ B)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (hr : r ≤ 3 ∨ h+r ≤ k) (hi : (A ∩ B).card ≤ r) :
    (((X.erase x).powersetCard (2*k-1)).filter (fun W =>
      partnerIn x (outside F x) A W ∧ partnerIn x (outside F x) B W)).card ≤
      multBound (X.card-1) k h r := by
  apply le_trans _ (common_limit ha hb hu hf ne hs hh hr hi)
  apply card_le_card_of_injOn (fun W => insert x W \ (A ∪ B))
  · intro W hw
    obtain ⟨_,⟨aw,a⟩,bw,b⟩ := mem_filter.mp hw
    have g : ∀ D E : Finset V, D ⊆ insert x W → insert x W \ E ∈ outside F x →
        insert x W \ (D ∪ E) ∈ tails (outside F x) (D \ E) := by
      intro D E hd he
      rw [mem_tails]
      refine ⟨disjoint_left.mpr fun _ h h' =>
        (mem_sdiff.mp h).2 (mem_union_left _ (mem_sdiff.mp h').1),?_⟩
      have eq : insert x W \ (D ∪ E) ∪ D \ E = insert x W \ E := by
        ext i
        simp only [mem_sdiff,mem_union]
        have e : i ∈ D → i ∈ insert x W := fun h => hd h
        tauto
      rwa [eq]
    exact mem_inter.mpr ⟨g A B aw b,by rw [union_comm A B]; exact g B A bw a⟩
  intro W hw U hu' e
  obtain ⟨hw,⟨aw,_⟩,bw,_⟩ := mem_filter.mp hw
  obtain ⟨hu',⟨au,_⟩,bu,_⟩ := mem_filter.mp hu'
  have he := sdiff_inj (union_subset aw bw) (union_subset au bu) e
  have xw := (subset_erase.mp (mem_powersetCard.mp hw).1).2
  have xu := (subset_erase.mp (mem_powersetCard.mp hu').1).2
  simpa [xw,xu] using congrArg (fun Z : Finset V => Z.erase x) he

def shortWeight (c r i : ℕ) := if i ≤ r then weight c i else 0

theorem short_charge (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (hr : r ≤ 3 ∨ h+r ≤ k) :
    let H := outside F x
    let m := (missing X k F x).card
    Furedi.offDiag H (fun A B => shortWeight (X.card-2*k) r (A ∩ B).card) ≤
      2*(H.card*m) + m*(m-1)*multBound (X.card-1) k h r := by
  intro H m
  let M := missing X k F x
  let U := (X.erase x).powersetCard (2*k-1)
  have hk : 1 ≤ k := by omega
  have g := sum_le_sum (s := U) fun W hw => narrow_dual hx hu hf hw hk r
  rw [sum_add_distrib,← mul_sum,← narrow_count M r U (partnerIn x H)] at g
  have a := narrow_count H r U (· ⊆ ·)
  have e : (∑ p ∈ narrow H r, (U.filter (fun W => p.1 ⊆ W ∧ p.2 ⊆ W)).card) =
      ∑ p ∈ narrow H r, weight (X.card-2*k) (p.1 ∩ p.2).card := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp,hp',_⟩ := mem_narrow.mp hp
    have he := common_unions
      (show 2*k ≤ (X.erase x).card by rw [card_erase_of_mem hx]; omega) hk
      (outside_sub hu hp) (outside_sub hu hp')
    rw [card_erase_of_mem hx,Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at he
    exact he
  rw [e,narrow_offDiag] at a
  unfold shortWeight
  apply a.le.trans
  apply g.trans
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (excess_inside hk hx hu hf))
  have hl : (narrow M r).card ≤ m*(m-1) := by
    apply (card_le_card (filter_subset ..)).trans
    rw [offDiag_card,Nat.mul_sub,mul_one]
  apply le_trans _ (Nat.mul_le_mul_right _ hl)
  apply sum_le_card_nsmul
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_narrow.mp hp
  exact short_fiber h₁ h₂ hu hf h₃ hs hh hr h₄

end Furedi.Small
