module

public import Erdos643Exact.SevenRoots

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Low degrees are impossible from 251 on. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

lemma seven_low (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hl : ∀ j ∈ X, surplus X.card 7 F j ≤ limit7 X.card) : False := by
  let s := (X.card.choose (7-2) : ℝ) / X.card
  have hn₀ : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hn₀
  have he : (X.card:ℝ)*s = X.card.choose (7-2) := by unfold s; field_simp
  obtain ⟨z₁,z₂⟩ := scale_exact (by decide : 5 ≤ 7) (by omega) he
  norm_num only [show (7-2)*(7-3)=20 by decide,
    show (7-2)*(7-3)*(7-4)=60 by decide,Nat.cast_ofNat] at z₁ z₂
  rcases le_or_gt X.card 320 with h|h
  · have hv : 250 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 250 ≤ X.card-1 by omega)
    have hv' : 249 ≤ ((X.card-2:ℕ):ℝ) := by exact_mod_cast (show 249 ≤ X.card-2 by omega)
    have g₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) ((X.card-2).choose (7-4)))
    have g₂ := mul_le_mul_of_nonneg_right (mul_le_mul hv hv' (by norm_num) (Nat.cast_nonneg _))
      (Nat.cast_nonneg (α := ℝ) ((X.card-3).choose (7-5)))
    have en := entries_fine (a := 952) (b := 976) (by decide) (by omega) (by decide) (by omega) hu hc he
    norm_num only [Nat.cast_ofNat] at en
    apply moment7 (g := 0) (I := 952/1000*7) hn hu hf hc hi hl hs he root7_250
      (by norm_num) (by norm_num) _ _ _ _ _ _
    · intro d
      unfold point7 uniform7
      simp only [ite_eq_left (by omega : X.card ≤ 520),ite_eq_left h]
      linarith only [hs]
    · unfold pair7 uniform7
      simp only [ite_eq_left (by omega : X.card ≤ 520),ite_eq_left h]
      linarith only [g₁,z₁,hs]
    · linarith only [en]
    · have hx : 251 ≤ (X.card:ℝ) := by exact_mod_cast (show 251 ≤ X.card by omega)
      linarith only [hx]
    · norm_num only [show 7-1=6 by decide,Nat.cast_ofNat]
      linarith only [g₁,z₁,hs]
    · norm_num only [show 7-1=6 by decide,Nat.cast_ofNat]
      linarith only [g₂,z₂,hs]
  rcases le_or_gt X.card 520 with e|e
  · have hv : 320 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 320 ≤ X.card-1 by omega)
    have hv' : 319 ≤ ((X.card-2:ℕ):ℝ) := by exact_mod_cast (show 319 ≤ X.card-2 by omega)
    have g₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) ((X.card-2).choose (7-4)))
    have g₂ := mul_le_mul_of_nonneg_right (mul_le_mul hv hv' (by norm_num) (Nat.cast_nonneg _))
      (Nat.cast_nonneg (α := ℝ) ((X.card-3).choose (7-5)))
    have en := entries_fine (a := 962) (b := 981) (by decide) (by omega) (by decide) (by omega) hu hc he
    norm_num only [Nat.cast_ofNat] at en
    apply moment7 (g := 0) (I := 962/1000*7) hn hu hf hc hi hl hs he root7_320
      (by norm_num) (by norm_num) _ _ _ _ _ _
    · intro d
      unfold point7 uniform7
      simp only [ite_eq_left (by omega : X.card ≤ 520),ite_eq_right (not_le.mpr h)]
      linarith only [hs]
    · unfold pair7 uniform7
      simp only [ite_eq_left (by omega : X.card ≤ 520),ite_eq_right (not_le.mpr h)]
      linarith only [g₁,z₁,hs]
    · linarith only [en]
    · have hx : 321 ≤ (X.card:ℝ) := by exact_mod_cast (show 321 ≤ X.card by omega)
      linarith only [hx]
    · norm_num only [show 7-1=6 by decide,Nat.cast_ofNat]
      linarith only [g₁,z₁,hs]
    · norm_num only [show 7-1=6 by decide,Nat.cast_ofNat]
      linarith only [g₂,z₂,hs]
  · have hv : 520 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 520 ≤ X.card-1 by omega)
    have hv' : 519 ≤ ((X.card-2:ℕ):ℝ) := by exact_mod_cast (show 519 ≤ X.card-2 by omega)
    have g₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) ((X.card-2).choose (7-4)))
    have g₂ := mul_le_mul_of_nonneg_right (mul_le_mul hv hv' (by norm_num) (Nat.cast_nonneg _))
      (Nat.cast_nonneg (α := ℝ) ((X.card-3).choose (7-5)))
    have en := entries_fine (a := 976) (b := 988) (by decide) (by omega) (by decide) (by omega) hu hc he
    norm_num only [Nat.cast_ofNat] at en
    apply moment7 (g := 10) (I := 976/1000*7) hn hu hf hc hi hl hs he root7_520
      (by norm_num) (by norm_num) _ _ _ _ _ _
    · intro d
      unfold point7 uniform7
      simp only [ite_eq_right (by omega : ¬ X.card ≤ 520)]
      linarith only [hs]
    · unfold pair7 uniform7
      simp only [ite_eq_right (by omega : ¬ X.card ≤ 520)]
      linarith only [g₁,z₁,hs]
    · linarith only [en]
    · have hx : 521 ≤ (X.card:ℝ) := by exact_mod_cast (show 521 ≤ X.card by omega)
      linarith only [hx]
    · norm_num only [show 7-1=6 by decide,Nat.cast_ofNat]
      linarith only [g₁,z₁,hs]
    · norm_num only [show 7-1=6 by decide,Nat.cast_ofNat]
      linarith only [g₂,z₂,hs]

end Weighted
end Furedi.Small
