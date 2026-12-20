module

public import Erdos643Exact.SixFirst

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The full first range of rank six. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma six_fifteen_arith {m q j g : ℕ} (hm : 4 ≤ m) (hq : q = m+2)
    (ha : 4*j ≤ 6*(q*m)) (hg : q*6 ≤ g+m) (he : g^2 ≤ 14*(j+g)) : False := by
  subst q
  have h : 5*m+12 ≤ g := by omega
  nlinarith only [ha,he,h,Nat.mul_le_mul_left g h,Nat.mul_le_mul_left (5*m) h,
    Nat.mul_le_mul_left m hm,hm]

lemma six_fifteen (hn : X.card = 15) (hi : ∀ i ∈ X, Upper (X.erase i) 6) :
    Centre X 6 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have hs := singleCap_sound (by decide) (by omega) hi hx hu hf hc hm
    (show singleCap X.card 6 3 = true by rw [hn]; decide +kernel)
  by_contra! h
  have he := missing_ge_two_weight (by decide) (by omega) hx hu hf hc h
  have hq := outside_eq (by decide) hx hu hc
  have ha := first_bound (by omega) hx hu hf hc hs (by decide) (by decide) (by decide)
  have hg := distinct_good (by decide) hx hu (fun _ _ g h' ne => (hs g h' ne).trans (by decide))
  rw [sum_degrees (outside_sub hu)] at hg
  have hj := good_collision (by decide) (by omega) hx hu hf
  dsimp only at hj
  rw [hn] at he hq ha hj
  exact six_fifteen_arith he hq ha hg hj

lemma centre_six_base (hn : 13 ≤ X.card) (hn' : X.card ≤ 70)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6) : Centre X 6 := by
  rcases hn.eq_or_lt with e|e
  · exact first_size (by decide) e.symm
  have hi' := erasure_upper (by omega : 2*6+2 ≤ X.card) hi
  rcases (show 14 ≤ X.card by omega).eq_or_lt with h|h
  · exact six_fourteen h.symm hi'
  rcases (show 15 ≤ X.card by omega).eq_or_lt with l|l
  · exact six_fifteen l.symm hi'
  exact six_short l hn' hi'

theorem upper_six_base (hn : 13 ≤ X.card) (hn' : X.card ≤ 70) : Upper X 6 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  exact centre_six_base hy ((card_le_card hs).trans hn') hi

#print axioms upper_six_base
end Furedi.Small
