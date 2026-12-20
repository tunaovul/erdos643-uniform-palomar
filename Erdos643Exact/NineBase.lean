module

public import Erdos643Exact.NineRow

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The eighteen intervals at rank nine. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

namespace NineTable
def Band (l r : ℕ) := ∀ n, l ≤ n → n ≤ r → ∃ a b u, a ≤ n ∧ n ≤ b ∧ nineCheck a b u = true

lemma band (a b u : ℕ) (e : nineCheck a b u = true) : Band a b :=
  fun _ hl hr => ⟨_,_,_,hl,hr,e⟩

lemma join {a b c : ℕ} (f : Band a b) (g : Band (b+1) c) : Band a c := by
  intro n h h'
  rcases le_or_gt n b with e|e
  · exact f n h e
  · exact g n e h'

lemma full : Band 29 180 :=
  join (band 29 35 4 (by decide +kernel)) <|
  join (band 36 40 4 (by decide +kernel)) <|
  join (band 41 46 3 (by decide +kernel)) <|
  join (band 47 55 3 (by decide +kernel)) <|
  join (band 56 68 3 (by decide +kernel)) <|
  join (band 69 77 3 (by decide +kernel)) <|
  join (band 78 82 2 (by decide +kernel)) <|
  join (band 83 87 2 (by decide +kernel)) <|
  join (band 88 93 2 (by decide +kernel)) <|
  join (band 94 99 2 (by decide +kernel)) <|
  join (band 100 105 2 (by decide +kernel)) <|
  join (band 106 112 2 (by decide +kernel)) <|
  join (band 113 119 2 (by decide +kernel)) <|
  join (band 120 126 2 (by decide +kernel)) <|
  join (band 127 132 2 (by decide +kernel)) <|
  join (band 133 138 2 (by decide +kernel)) <|
  join (band 139 143 2 (by decide +kernel)) <|
  band 144 180 2 (by decide +kernel)
end NineTable

lemma centre_nine_base (hn : 19 ≤ X.card) (hn' : X.card ≤ 180)
    (hi : ∀ Z ⊆ X, 19 ≤ Z.card → Z.card < X.card → Upper Z 9) : Centre X 9 := by
  rcases hn.eq_or_lt with e|e
  · exact first_size (by decide) e.symm
  rcases le_or_gt X.card 28 with h|h
  · have t := scan_ok band_nine (show X.card-20 < 9 by omega)
    rw [Nat.add_sub_of_le (by omega : 2*9+2 ≤ X.card)] at t
    exact base_sound (by decide) e (erasure_upper e hi) t
  obtain ⟨_,_,_,hl,hr,t⟩ := NineTable.full X.card h hn'
  exact nine_row hl hr (erasure_upper e hi) t

theorem upper_nine_base (hn : 19 ≤ X.card) (hn' : X.card ≤ 180) : Upper X 9 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  exact centre_nine_base hy ((card_le_card hs).trans hn') hi

#print axioms upper_nine_base
end Furedi.Small
