module

public import Erdos643Exact.SevenLow

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Completion of rank seven. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma seven_tail (hn : 251 ≤ X.card)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7) : Centre X 7 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rcases le_or_gt X.card 1100 with hr|hr
  · rcases le_or_gt (degree F x) (0.5*S X.card 7) with h|h
    · exact (Weighted.seven_low hn hu hf hc hi (seven_cross hn hu hf hc hi hx hm hr h)).elim
    exact seven_half hn hu hf hc hi hx hr h
  rcases le_or_gt (degree F x) (0.76*S X.card 7) with h|h
  · exfalso
    apply Weighted.seven_low hn hu hf hc hi
    intro i hii
    rw [limit7,ite_eq_right (by omega : ¬ X.card ≤ 320),ite_eq_right (by omega : ¬ X.card ≤ 520),
      ite_eq_right (by omega : ¬ X.card ≤ 1100)]
    have hd := seven_gap hn hu hf hc hi hx hr h
    exact (surplus_le (by decide : 5 ≤ 7) (by omega)).trans
      ((div_le_iff₀ (S_pos (by omega))).mpr ((hm i hii).trans hd.le))
  apply seven_finish (by omega) hx hu hf hc hi
  refine Or.inr (Or.inr (Or.inr ⟨?_,by omega⟩))
  have e := degree_outside F x
  rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
  linarith only [e,h]

end Furedi.Small

open Finset
namespace Furedi
open Furedi.Small
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_7 (hk : 7 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  rcases hk.eq_or_lt with rfl|ht
  · apply upper_induction _ (by decide) hn
    intro Y _ hy hi
    rcases le_or_gt Y.card 85 with h|h
    · exact centre_seven_base hy h hi
    rcases le_or_gt Y.card 250 with e|e
    · exact seven_spectral h e hi
    exact seven_tail e hi
  exact upper_ge_8 ht hn

open scoped Classical in
theorem formula_ge_7 (hk : 7 ≤ k) (hn : 2*k+1 ≤ X.card) :
    ((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_7 hk hn)

#print axioms formula_ge_7
end Furedi


