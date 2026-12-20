module

public import Erdos643Exact.FiveLocal

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Initial range at rank five. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma five_three (hn : 18 ≤ X.card) (hr : X.card ≤ 41)
    (hi : ∀ i ∈ X, Upper (X.erase i) 5) : Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,five_local hn hx hu hf hc ?_⟩
  rcases le_or_gt X.card 26 with h26|h26
  · exact iter_start (by decide) (by omega) hi hx hu hf hc hm (it5_18 (by omega) h26)
  rcases le_or_gt X.card 34 with h34|h34
  · exact iter_start (by decide) (by omega) hi hx hu hf hc hm (it5_27 (by omega) h34)
  rcases le_or_gt X.card 38 with h38|h38
  · exact iter_start (by decide) (by omega) hi hx hu hf hc hm (it5_35 (by omega) h38)
  rcases le_or_gt X.card 39 with h39|h39
  · exact iter_start (by decide) (by omega) hi hx hu hf hc hm (it5_39 (by omega) h39)
  rcases le_or_gt X.card 40 with h40|h40
  · exact iter_start (by decide) (by omega) hi hx hu hf hc hm (it5_40 (by omega) h40)
  exact it5_41 (by omega) hi hx hu hf hc hm

lemma centre_five_base (hn : 11 ≤ X.card) (hr : X.card ≤ 41)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5) : Centre X 5 := by
  rcases hn.eq_or_lt with e|e
  · exact centre_11 e.symm
  have hi' := erasure_upper (by omega : 2*5+2 ≤ X.card) hi
  rcases (show 12 ≤ X.card by omega).eq_or_lt with h|h
  · exact centre_12 h.symm hi'
  rcases (show 13 ≤ X.card by omega).eq_or_lt with l|l
  · exact five_thirteen l.symm hi'
  rcases le_or_gt X.card 17 with v|v
  · exact five_two l v hi'
  exact five_three v hr hi'

theorem upper_five_base (hn : 11 ≤ X.card) (hr : X.card ≤ 41) : Upper X 5 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  exact centre_five_base hy ((card_le_card hs).trans hr) hi

#print axioms upper_five_base
end Furedi.Small
