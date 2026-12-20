module

public import Erdos643Exact.MiddleLarge

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Induction up to k³. -/

@[expose] public section

open Finset
namespace Furedi
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

/-- A form of strong induction allowing arbitrary restrictions of the ground set. -/
theorem upper_induction
    (step : ∀ Y ⊆ X, 2*k+1 ≤ Y.card →
      (∀ Z ⊆ Y, 2*k+1 ≤ Z.card → Z.card < Y.card → Upper Z k) → Centre Y k)
    (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  suffices ∀ m, ∀ Y ⊆ X, 2*k+1 ≤ Y.card → Y.card = m → Upper Y k from
    this _ X (Subset.refl _) hn rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Y hs hy he
    apply upper_of_centre hk hy
    exact step Y hs hy fun Z hz h₁ h₂ =>
      ih _ (h₂.trans_eq he) Z (hz.trans hs) h₁ rfl

lemma erasure_upper (hn : 2*k+2 ≤ X.card)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    ∀ i ∈ X, Upper (X.erase i) k := by
  intro i h
  apply hi _ (erase_subset ..) <;> rw [card_erase_of_mem h] <;> omega

theorem middle_step (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ k^3)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (test : 3*k+2 ≤ X.card → MiddleTest X.card k) : Centre X k := by
  rcases le_or_gt X.card (3*k+1) with h|h
  · exact centre_through_boundary hk hn h
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  exact ⟨x,hx,middle_of_test hk h hn' (erasure_upper (by omega) hi) hu hf hc hx hm (test h)⟩

/-- Unconditional upper bound through k³ for k ≥ 300. -/
theorem upper_cube_large (hk : 300 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ k^3) :
    Upper X k := by
  apply upper_induction _ (by omega) hn
  intro Y hs hy hi
  have hle := (card_le_card hs).trans hn'
  exact middle_step (by omega) hy hle hi fun h => middle_test_large hk h hle

end Furedi
