module

public import Erdos643Exact.SevenCaps

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank seven through n=85. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma seven_short (hl : 17 ≤ X.card) (hr : X.card ≤ 85)
    (hi : ∀ i ∈ X, Upper (X.erase i) 7) : Centre X 7 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rcases le_or_gt X.card 30 with h|h
  · have hs := singleCap_sound (by decide) (by omega) hi hx hu hf hc hm (cap73 _ hl h)
    exact collision_finish (by decide) (by omega) hx hu hf hc hs (by decide)
      (first_bound (by omega) hx hu hf hc hs (by decide) (by decide) (by decide)) (by omega)
  rcases le_or_gt X.card 36 with e|e
  · have hs := singleCap_sound (by decide) (by omega) hi hx hu hf hc hm (cap74 _ h e)
    exact collision_finish (by decide) (by omega) hx hu hf hc hs (by decide)
      (high_bound (a := 4) (l := 17) (by omega) hx hu hf hc hs (by decide) (by decide)
        (by omega) (by omega) (by decide +kernel)) (by omega)
  have hs := singleCap_sound (by decide) (by omega) hi hx hu hf hc hm (cap75 _ e hr)
  exact collision_finish (by decide) (by omega) hx hu hf hc hs (by decide)
    (high_bound (a := 12) (l := 23) (by omega) hx hu hf hc hs (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)) (by omega)

lemma centre_seven_base (hn : 15 ≤ X.card) (hn' : X.card ≤ 85)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7) : Centre X 7 := by
  rcases hn.eq_or_lt with e|e
  · exact first_size (by decide) e.symm
  have hi' := erasure_upper (by omega : 2*7+2 ≤ X.card) hi
  rcases (show 16 ≤ X.card by omega).eq_or_lt with h|h
  · exact seven_sixteen h.symm hi'
  exact seven_short h hn' hi'

theorem upper_seven_base (hn : 15 ≤ X.card) (hn' : X.card ≤ 85) : Upper X 7 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  exact centre_seven_base hy ((card_le_card hs).trans hn') hi

#print axioms upper_seven_base
end Furedi.Small
