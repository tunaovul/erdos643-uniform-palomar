module

public import Erdos643Exact.FourEndpoint

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank four for every initial size through twenty-three. -/

@[expose] public section

noncomputable section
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

open Rect
variable {a b c d e g l u z : ℝ}

lemma four_nineteen (hn : 19 ≤ X.card) (hr : X.card ≤ 23)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4) : Centre X 4 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  by_contra g
  have h := early_four (by omega) hx hu hf hc hi g
  have e := outside_eq (by decide) hx hu hc
  have hi' := erasure_upper (show 2*4+2 ≤ X.card by omega) hi
  rcases show X.card = 19 ∨ X.card = 20 ∨ X.card = 21 ∨ X.card = 22 ∨ X.card = 23 by omega with
    v|v|v|v|v
  · have c := cap_19 v hi' hx hu hf hc hm
    rw [v] at h e
    norm_num [Early,padSum,ordinaryCap,pieceCap,Nat.choose_eq_factorial_div_factorial] at h e
    omega
  · have c := cap_20 v hi' hx hu hf hc hm
    rw [v] at h e
    norm_num [Early,padSum,ordinaryCap,pieceCap,Nat.choose_eq_factorial_div_factorial] at h e
    omega
  · have c := cap_21 v hi' hx hu hf hc hm
    rw [v] at h e
    norm_num [Early,padSum,ordinaryCap,pieceCap,Nat.choose_eq_factorial_div_factorial] at h e
    omega
  · have c := cap_22 v hi' hx hu hf hc hm
    rw [v] at h e
    norm_num [Early,padSum,ordinaryCap,pieceCap,Nat.choose_eq_factorial_div_factorial] at h e
    omega
  · have c := cap_23 v hi' hx hu hf hc hm
    rw [v] at h e
    norm_num [Early,padSum,ordinaryCap,pieceCap,Nat.choose_eq_factorial_div_factorial] at h e
    omega

lemma centre_four_base (hn : 9 ≤ X.card) (hr : X.card ≤ 23)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4) : Centre X 4 := by
  rcases hn.eq_or_lt with e|e
  · exact centre_9 e.symm
  rcases le_or_gt X.card 15 with v|v
  · exact four_start e v (erasure_upper e hi)
  rcases le_or_gt X.card 17 with a|a
  · exact four_sixteen v a hi
  rcases (show 18 ≤ X.card by omega).eq_or_lt with b|b
  · exact four_eighteen b.symm hi
  exact four_nineteen b hr hi

theorem upper_four_base (hn : 9 ≤ X.card) (hr : X.card ≤ 23) : Upper X 4 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  exact centre_four_base hy ((card_le_card hs).trans hr) hi

#print axioms upper_four_base
end Four
end Furedi.Small
