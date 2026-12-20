module

public import Erdos643Exact.SharpUpper
public import Erdos643Exact.NineMass

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Completion of rank nine. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

lemma nine_tail (hn : 1301 ≤ X.card)
    (hi : ∀ Z ⊆ X, 19 ≤ Z.card → Z.card < X.card → Upper Z 9) : Centre X 9 := by
  intro F hu hf hc
  by_cases h : ∃ x ∈ X, 0.78*S X.card 9 < degree F x
  · obtain ⟨x,hx,hd⟩ := h
    refine ⟨x,hx,nine_finish (by omega) hx hu hf hc
      (nine_empty (by omega) hx hu hf hc hi (Or.inr ⟨?_,hn⟩))⟩
    have e := degree_outside F x
    rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
    have hm : 50*((missing X 9 F x).card:ℝ) ≤ 11*S X.card 9 := by linarith only [e,hd]
    unfold S at hm
    exact_mod_cast hm
  push Not at h
  have hl : ∀ i ∈ X, degree F i ≤ 0.30*S X.card 9 := by
    intro i hii
    exact ((degree_gap9 hn hu hf hc hi hii).resolve_right (h i hii).not_gt).le
  let s := (X.card.choose (9-2) : ℝ) / X.card
  have hn₀ : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hn₀
  have he : (X.card:ℝ)*s = X.card.choose (9-2) := by unfold s; field_simp
  have h₁ := marked_lower9 hn hu hf hc hi hl hs he
  obtain ⟨_,h₂,h₃⟩ := scale9 hn hs he
  have hs' : 0 < 11*s := by positivity
  have h₄ := sharp_upper (by decide : 4 ≤ 9) hf hs'
    (joint_of_scale (by decide) hf hs' h₂ h₃)
  rw [← he] at h₄
  exfalso
  linarith only [h₄,pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0),
    show 0 < (X.card:ℝ)^4*s^2 by positivity]

end Furedi.Small

open Finset
namespace Furedi
open Furedi.Small
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_9 (hk : 9 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  rcases hk.eq_or_lt with rfl|ht
  · apply upper_induction _ (by decide) hn
    intro Y _ hy hi
    rcases le_or_gt Y.card 180 with h|h
    · exact centre_nine_base hy h hi
    rcases le_or_gt Y.card 1300 with e|e
    · exact nine_spectral h e hi
    exact nine_tail e hi
  exact upper_ge_10 ht hn

open scoped Classical in
theorem formula_ge_9 (hk : 9 ≤ k) (hn : 2*k+1 ≤ X.card) :
    ((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_9 hk hn)

#print axioms formula_ge_9
end Furedi
