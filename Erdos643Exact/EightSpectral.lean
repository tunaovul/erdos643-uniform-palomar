module

public import Erdos643Exact.EightRatio

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The three spectral intervals for rank eight. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma eight_R (hl : 111 ≤ n) (hr : n ≤ 600) :
    R n 8*D n 8 + 1.5*P n 8 ≤ D n 8 := by
  have p := eight_P (show 8 ≤ n by omega)
  have hp := P_pos (by decide : 1 ≤ 8) (show 8+1 ≤ n by omega)
  have hs := S_pos (show 8 ≤ n by omega)
  rcases le_or_gt n 400 with h|h
  · apply eight_R_aux (a := 14) hl hr (by norm_num) (by omega)
    have sd := eight_SD (a := 111) (b := 100) (c := 58) (by decide) (by omega : 111 ≤ n)
      (by decide +kernel)
    have e : (n:ℝ) ≤ 400 := by exact_mod_cast (show n ≤ 400 by omega)
    norm_num at sd ⊢
    linarith only [sd,p,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e hs.le,hs]
  rcases le_or_gt n 560 with h'|h'
  · apply eight_R_aux (a := 55) hl hr (by norm_num) (by omega)
    have sd := eight_SD (a := 401) (b := 100) (c := 86) (by decide) (by omega : 401 ≤ n)
      (by decide +kernel)
    have e : (n:ℝ) ≤ 560 := by exact_mod_cast (show n ≤ 560 by omega)
    norm_num at sd ⊢
    linarith only [sd,p,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e hs.le,hs]
  · apply eight_R_aux (a := 78) hl hr (by norm_num) (by omega)
    have sd := eight_SD (a := 561) (b := 100) (c := 90) (by decide) (by omega : 561 ≤ n)
      (by decide +kernel)
    have e : (n:ℝ) ≤ 600 := by exact_mod_cast (show n ≤ 600 by omega)
    norm_num at sd ⊢
    linarith only [sd,p,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e hs.le,hs]

lemma eight_spectral (hl : 111 ≤ X.card) (hr : X.card ≤ 600)
    (hi : ∀ Z ⊆ X, 17 ≤ Z.card → Z.card < X.card → Upper Z 8) :
    Centre X 8 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,eight_finish hl hx hu hf hc hi (Or.inl ?_)⟩
  have e := spectral_boost (by decide) (by omega) (erasure_upper (by omega) hi)
    hu hf hc hx hm (eight_R hl hr)
  have h := eight_P (show 8 ≤ X.card by omega)
  have hs := S_pos (show 8 ≤ X.card by omega)
  linarith only [h,e,hs,mul_le_mul_of_nonneg_right (show (X.card:ℝ) ≤ 600 by exact_mod_cast hr) hs.le]

theorem upper_eight_spectral (hl : 17 ≤ X.card) (hr : X.card ≤ 600) : Upper X 8 := by
  apply upper_induction _ (by decide) hl
  intro Y hs hy hi
  rcases le_or_gt Y.card 110 with h|h
  · exact centre_eight_base hy h hi
  exact eight_spectral h ((card_le_card hs).trans hr) hi

#print axioms upper_eight_spectral
end Furedi.Small
