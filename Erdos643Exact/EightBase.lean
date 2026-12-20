module

public import Erdos643Exact.EightRow

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The twenty-two intervals at rank eight. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

namespace EightTable
def Band (l r : ℕ) := ∀ n, l ≤ n → n ≤ r → ∃ a b u, a ≤ n ∧ n ≤ b ∧ eightMid a b u = true

lemma band (a b u : ℕ) (e : eightMid a b u = true) : Band a b :=
  fun _ hl hr => ⟨_,_,_,hl,hr,e⟩

lemma join {a b c : ℕ} (f : Band a b) (g : Band (b+1) c) : Band a c := by
  intro n h h'
  rcases le_or_gt n b with e|e
  · exact f n h e
  · exact g n e h'

lemma full : Band 26 110 :=
  join (band 26 27 4 (by decide +kernel)) <|
  join (band 28 28 4 (by decide +kernel)) <|
  join (band 29 29 4 (by decide +kernel)) <|
  join (band 30 31 3 (by decide +kernel)) <|
  join (band 32 34 3 (by decide +kernel)) <|
  join (band 35 38 3 (by decide +kernel)) <|
  join (band 39 44 3 (by decide +kernel)) <|
  join (band 45 47 3 (by decide +kernel)) <|
  join (band 48 49 2 (by decide +kernel)) <|
  join (band 50 51 2 (by decide +kernel)) <|
  join (band 52 53 2 (by decide +kernel)) <|
  join (band 54 55 2 (by decide +kernel)) <|
  join (band 56 58 2 (by decide +kernel)) <|
  join (band 59 61 2 (by decide +kernel)) <|
  join (band 62 64 2 (by decide +kernel)) <|
  join (band 65 67 2 (by decide +kernel)) <|
  join (band 68 71 2 (by decide +kernel)) <|
  join (band 72 75 2 (by decide +kernel)) <|
  join (band 76 78 2 (by decide +kernel)) <|
  join (band 79 81 2 (by decide +kernel)) <|
  join (band 82 102 2 (by decide +kernel)) <|
  band 103 110 2 (by decide +kernel)
end EightTable

lemma centre_eight_base (hn : 17 ≤ X.card) (hn' : X.card ≤ 110)
    (hi : ∀ Z ⊆ X, 17 ≤ Z.card → Z.card < X.card → Upper Z 8) : Centre X 8 := by
  rcases hn.eq_or_lt with e|e
  · exact first_size (by decide) e.symm
  have hi' := erasure_upper (by omega : 2*8+2 ≤ X.card) hi
  rcases (show 18 ≤ X.card by omega).eq_or_lt with h|h
  · exact eight_eighteen h.symm hi'
  rcases le_or_gt X.card 25 with hl|hl
  · exact eight_near h hl hi'
  obtain ⟨_,_,_,hl,hr,t⟩ := EightTable.full X.card hl hn'
  exact eight_row hl hr hi' t

theorem upper_eight_base (hn : 17 ≤ X.card) (hn' : X.card ≤ 110) : Upper X 8 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  exact centre_eight_base hy ((card_le_card hs).trans hn') hi

#print axioms upper_eight_base
end Furedi.Small
