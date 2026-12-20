module

public import Erdos643Exact.NineEmpty

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The spectral range for rank nine. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}


lemma J_nine : J 9 = 24310 := by
  rw [J,← fastChoose_eq,show fastChoose (2*9-1) 9 = 24310 by decide +kernel]
  norm_num

lemma nine_R (hl : 201 ≤ n) (hr : n ≤ 1300) : R n 9 ≤ 0.95 := by
  have hj := J_nine
  have hd := D_pos (show 2*9 ≤ n by omega)
  have hg := G_pos (by decide : 3 ≤ 9) (show 2*9+1 ≤ n by omega)
  have hs := S_pos (show 9 ≤ n by omega)
  have hd' : 130000 ≤ D n 9 := by
    unfold D
    have e : 130000 ≤ (191:ℕ).choose 8 := by rw [← fastChoose_eq]; decide +kernel
    exact_mod_cast e.trans (Nat.choose_le_choose 8 (show 191 ≤ n-1-9 by omega))
  have rn : (n:ℝ) ≤ 1300 := by exact_mod_cast hr
  have h₁ : ((n:ℝ)-1) / D n 9 ≤ 0.01 := by
    rw [div_le_iff₀ hd]
    linarith only [hd',rn]
  have h₂ : (n:ℝ) * (n-9) * S n 9 ≤ 0.94 * (9^2 * J 9 * G n 9) := by
    rw [hj]
    by_cases e : n ≤ 900
    · have d := D_delete (a := 2) (by decide : 2 ≤ 9) (by omega : 9+1 ≤ n) (by omega)
      have g := G_fraction (a := 20) (by decide : 3 ≤ 9) (by omega : 2*9+1 ≤ n) (by omega)
      norm_num at d g
      have e' : (n:ℝ) ≤ 900 := by exact_mod_cast e
      linarith only [d,g,hg,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Nat.cast_nonneg (α := ℝ) n) e' 2) hs.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs.le]
    rcases le_or_gt n 1000 with e'|e'
    · have d := D_delete (a := 3) (by decide : 2 ≤ 9) (by omega : 9+1 ≤ n) (by omega)
      have g := G_fraction (a := 20) (by decide : 3 ≤ 9) (by omega : 2*9+1 ≤ n) (by omega)
      norm_num at d g
      have e' : (n:ℝ) ≤ 1000 := by exact_mod_cast e'
      linarith only [d,g,hg,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Nat.cast_nonneg (α := ℝ) n) e' 2) hs.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs.le]
    · have d := D_delete (a := 13) (by decide : 2 ≤ 9) (by omega : 9+1 ≤ n) (by omega)
      have g := G_fraction (a := 120) (by decide : 3 ≤ 9) (by omega : 2*9+1 ≤ n) (by omega)
      norm_num at d g
      linarith only [d,g,hg,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Nat.cast_nonneg (α := ℝ) n) rn 2) hs.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hs.le]
  rw [R_formula (by decide) (by omega),Nat.cast_ofNat]
  have hj' := J_pos (by decide : 1 ≤ 9)
  linarith only [h₁,(div_le_iff₀ (by positivity : 0 < (9:ℝ)^2 * J 9 * G n 9)).mpr h₂]

lemma nine_spectral (hl : 181 ≤ X.card) (hr : X.card ≤ 1300)
    (hi : ∀ Z ⊆ X, 19 ≤ Z.card → Z.card < X.card → Upper Z 9) :
    Centre X 9 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,nine_finish hl hx hu hf hc ?_⟩
  have hi' := erasure_upper (by omega : 2*9+2 ≤ X.card) hi
  rcases le_or_gt X.card 200 with e|e
  · apply no_heavy_one (by decide) (by omega)
    exact missing_lt (by decide) (by decide) hl e (by decide : 2 < 9) hi' hu hf hc hx hm
      (by decide +kernel) (by decide +kernel)
  apply nine_empty e hx hu hf hc hi
  left
  have hR := nine_R e hr
  have hR' : R X.card 9 < 1 := by linarith
  have hq := max_outside_P (by decide) (by omega) hi' hu hf hc hx hm hR'
  rw [le_div_iff₀ (sub_pos.mpr hR')] at hq
  have p := P_formula (by decide : 1 ≤ 9) (by omega : 9 ≤ X.card)
  rw [J_nine,Nat.cast_ofNat] at p
  have hr' : (X.card:ℝ) ≤ 1300 := by exact_mod_cast hr
  have hs := S_pos (show 9 ≤ X.card by omega)
  have h : 6*((outside F x).card:ℝ) ≤ S X.card 9 := by
    linarith only [p,hq,hs,mul_le_mul_of_nonneg_right hr' hs.le,
      mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) (outside F x).card)]
  rw [outside_eq (by decide) hx hu hc,Nat.cast_add,S] at h
  have h' : 6*((missing X 9 F x).card:ℝ) ≤ (X.card-1).choose (9-1) := by
    linarith only [h,Nat.cast_nonneg (α := ℝ) ((X.card-1)/9)]
  exact_mod_cast h'

theorem upper_nine_spectral (hl : 19 ≤ X.card) (hr : X.card ≤ 1300) : Upper X 9 := by
  apply upper_induction _ (by decide) hl
  intro Y hs hy hi
  rcases le_or_gt Y.card 180 with h|h
  · exact centre_nine_base hy h hi
  exact nine_spectral h ((card_le_card hs).trans hr) hi

#print axioms upper_nine_spectral
end Furedi.Small
