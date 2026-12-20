module

public import Erdos643Exact.SixFinite

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Completion of rank six. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma six_tail (hn : 74 ≤ X.card)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6) : Centre X 6 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rcases le_or_gt X.card 457 with hr|hr
  · rcases le_or_gt (degree F x) (0.45*S X.card 6) with h|h
    · exact (six_finite hn hr hx hu hf hc hi hm h).elim
    exact six_high hn hr hx hu hf hc hi h.le
  rcases le_or_gt (degree F x) (0.72*S X.card 6) with h|h
  · exfalso
    apply Weighted.low6_458 hr hu hf hc hi
    intro i hii
    have hd := six_gap hr hx hu hf hc hi h
    exact (surplus_le (by decide : 5 ≤ 6) (by omega)).trans
      ((div_le_iff₀ (S_pos (by omega))).mpr ((hm i hii).trans hd.le))
  apply finish6_458 hr hx hu hf hc hi
  have e := degree_outside F x
  rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
  linarith only [e,h]

end Furedi.Small

open Finset
namespace Furedi
open Furedi.Small
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_6 (hk : 6 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  rcases hk.eq_or_lt with rfl|ht
  · apply upper_induction _ (by decide) hn
    intro Y _ hy hi
    rcases le_or_gt Y.card 70 with h|h
    · exact centre_six_base hy h hi
    rcases le_or_gt Y.card 73 with e|e
    · exact six_cap_end h e (erasure_upper (by omega) hi)
    exact six_tail e hi
  exact upper_ge_7 ht hn

open scoped Classical in
theorem formula_ge_6 (hk : 6 ≤ k) (hn : 2*k+1 ≤ X.card) :
    ((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_6 hk hn)

#print axioms formula_ge_6
end Furedi



