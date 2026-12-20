module

public import Erdos643Exact.EightMass
public import Erdos643Exact.Ge9

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Completion of rank eight. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

lemma eight_tail (hn : 601 ≤ X.card)
    (hi : ∀ Z ⊆ X, 17 ≤ Z.card → Z.card < X.card → Upper Z 8) : Centre X 8 := by
  intro F hu hf hc
  by_cases h : ∃ x ∈ X, 0.75*S X.card 8 < degree F x
  · obtain ⟨x,hx,hd⟩ := h
    refine ⟨x,hx,eight_finish (by omega) hx hu hf hc hi (Or.inr ⟨?_,hn⟩)⟩
    have e := degree_outside F x
    rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
    linarith only [e,hd]
  push Not at h
  have hl : ∀ i ∈ X, degree F i ≤ cutoff8 X.card*S X.card 8 := by
    intro i hii
    exact ((degree_gap8 hn hu hf hc hi hii).resolve_right (h i hii).not_gt).le
  let s := (X.card.choose (8-2) : ℝ) / X.card
  have hn₀ : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hn₀
  have he : (X.card:ℝ)*s = X.card.choose (8-2) := by unfold s; field_simp
  have h₁ := Weighted.marked_lower8 hn hu hf hc hi hl hs he
  obtain ⟨_,h₂,h₃⟩ := Weighted.scale8 hn hs he
  have hv := Weighted.valid8 hn hu hf hc hi hl hs he
  have h₄ := Weighted.sharp_upper (by decide) hf hv (by norm_num : (0:ℝ) ≤ 2.5)
    (Weighted.joint_of_scale (by decide) hf hv h₂ h₃ (by norm_num))
  rw [← he] at h₄
  exfalso
  linarith only [h₄,pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0),
    show 0 < (X.card:ℝ)^4*s^2 by positivity]

end Furedi.Small

open Finset
namespace Furedi
open Furedi.Small
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_8 (hk : 8 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  rcases hk.eq_or_lt with rfl|ht
  · apply upper_induction _ (by decide) hn
    intro Y _ hy hi
    rcases le_or_gt Y.card 110 with h|h
    · exact centre_eight_base hy h hi
    rcases le_or_gt Y.card 600 with e|e
    · exact eight_spectral h e hi
    exact eight_tail e hi
  exact upper_ge_9 ht hn

open scoped Classical in
theorem formula_ge_8 (hk : 8 ≤ k) (hn : 2*k+1 ≤ X.card) :
    ((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_8 hk hn)

#print axioms formula_ge_8
end Furedi

