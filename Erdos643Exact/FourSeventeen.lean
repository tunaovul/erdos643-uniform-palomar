module

public import Erdos643Exact.TwinCount

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank four up to seventeen points. -/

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
variable {p q j : V}

lemma four_threshold (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) :
    let m := (missing X 4 F x).card
    let w := (X.card-6).choose 2
    w+(X.card-8).choose 2 ≤ m ∨
      3*w ≤ 2*max 7 ((X.card-4)/2)+(X.card-3)/2+2*m := by
  have g : ¬ SmallInter (outside F x) 2 := fun hs =>
    h (local_four hn (erasure_upper (by omega) hi) hx hu hf hc hs)
  obtain ⟨p,hp,q,hq,e⟩ := twin_exists (outside_sub hu) g
  exact twin_count hn hx hu hf hc hi hp hq e

lemma four_sixteen (hn : 16 ≤ X.card) (hr : X.card ≤ 17)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4) : Centre X 4 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  by_contra g
  have h := four_threshold (by omega) hx hu hf hc hi g
  have hi' := erasure_upper (show 2*4+2 ≤ X.card by omega) hi
  have he := union_improved (by omega) hi' hx hu hf hc
  dsimp only at he h
  have e := outside_eq (by decide) hx hu hc
  rw [e] at he
  rcases show X.card = 16 ∨ X.card = 17 by omega with v|v
  · have a : QuadStart X.card 4 134 := by
      rw [v]
      norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
    have b : Start X.card 134 58 := by rw [v]; unfold Start; decide +kernel
    have z := QuadStart.sound (by decide) (by omega) hi' hx hu hf hc hm a
    have y : 58 ≤ (missing X 4 F x).card := by
      rw [v] at h
      norm_num [Nat.choose] at h
      omega
    exact union_forbid (v := X.card-1) (by omega) y (by omega) b.1 b.2 he
  · have a : QuadStart X.card 4 204 := by
      rw [v]
      norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
    have b : Start X.card 204 72 := by rw [v]; unfold Start; decide +kernel
    have z := QuadStart.sound (by decide) (by omega) hi' hx hu hf hc hm a
    have y : 72 ≤ (missing X 4 F x).card := by
      rw [v] at h
      norm_num [Nat.choose] at h
      omega
    exact union_forbid (v := X.card-1) (by omega) y (by omega) b.1 b.2 he

theorem upper_four_first (hn : 9 ≤ X.card) (hr : X.card ≤ 17) : Upper X 4 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  rcases hy.eq_or_lt with e|e
  · exact centre_9 e.symm
  rcases le_or_gt Y.card 15 with v|v
  · exact four_start e v (erasure_upper e hi)
  exact four_sixteen v ((card_le_card hs).trans hr) hi

#print axioms upper_four_first
end Four
end Furedi.Small
