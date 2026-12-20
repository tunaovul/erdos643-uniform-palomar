module

public import Erdos643Exact.SurplusMax

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exclusion by the maximum and the mean for sizes through 52. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma centre_five_mean (hn : 42 ≤ X.card) (hr : X.card ≤ 52)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5) : Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rcases le_or_gt (degree F x) (0.30*S X.card 5) with hd|hd
  · exfalso
    rcases le_or_gt X.card 48 with h0|h0
    · have g := five_cross (i := 41) (j := 47) (z := 0.0188) hn (by omega) (by omega)
        (by decide) (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
      apply surplus_max (by decide) (by omega) hu hc hm g
      have h₁ : 41 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 41 ≤ X.card-1 by omega)
      have h₂ : (X.card:ℝ) ≤ 48 := by exact_mod_cast (show X.card ≤ 48 by omega)
      have he : (4:ℝ)/((X.card-1:ℕ):ℝ) ≤ 4/41 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
      linarith only [he,h₂]
    rcases le_or_gt X.card 51 with h1|h1
    · have g := five_cross (i := 48) (j := 50) (z := 0.01797) hn (by omega) (by omega)
        (by decide) (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
      apply surplus_max (by decide) (by omega) hu hc hm g
      have h₁ : 48 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 48 ≤ X.card-1 by omega)
      have h₂ : (X.card:ℝ) ≤ 51 := by exact_mod_cast (show X.card ≤ 51 by omega)
      have he : (4:ℝ)/((X.card-1:ℕ):ℝ) ≤ 4/48 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
      linarith only [he,h₂]
    · have g := five_cross (i := 51) (j := 51) (z := 0.01772) hn (by omega) (by omega)
        (by decide) (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
      apply surplus_max (by decide) (by omega) hu hc hm g
      have h₁ : 51 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 51 ≤ X.card-1 by omega)
      have h₂ : (X.card:ℝ) ≤ 52 := by exact_mod_cast (show X.card ≤ 52 by omega)
      have he : (4:ℝ)/((X.card-1:ℕ):ℝ) ≤ 4/51 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
      linarith only [he,h₂]
  exact five_high hn (by omega) hx hu hf hc hi hd.le

theorem upper_five_mean (hn : 11 ≤ X.card) (hr : X.card ≤ 52) : Upper X 5 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  rcases le_or_gt Y.card 41 with he|he
  · exact centre_five_base hy he hi
  exact centre_five_mean he ((card_le_card hs).trans hr) hi

#print axioms upper_five_mean
end Furedi.Small
