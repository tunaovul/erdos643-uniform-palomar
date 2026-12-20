module

public import Erdos643Exact.SevenHeavy

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The three spectral intervals for rank seven. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma seven_R (hl : 86 ≤ n) (hr : n ≤ 250) :
    R n 7*D n 7 + 1.5*P n 7 ≤ D n 7 := by
  have p := seven_P (show 7 ≤ n by omega)
  have hp := P_pos (by decide : 1 ≤ 7) (show 7+1 ≤ n by omega)
  have hs := S_pos (show 7 ≤ n by omega)
  rcases le_or_gt n 190 with h|h
  · apply seven_R_aux (a  := 13) hl hr (by norm_num) (by omega)
    have sd := seven_SD (a := 86) (b := 100) (c := 58) (by decide) (by omega : 86 ≤ n)
      (by decide +kernel)
    have e : (n:ℝ) ≤ 190 := by exact_mod_cast (show n ≤ 190 by omega)
    norm_num at sd ⊢
    linarith only [sd,p,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e hs.le,hs]
  rcases le_or_gt n 230 with h'|h'
  · apply seven_R_aux (a := 30) hl hr (by norm_num) (by omega)
    have sd := seven_SD (a := 191) (b := 100) (c := 79) (by decide) (by omega : 191 ≤ n)
      (by decide +kernel)
    have e : (n:ℝ) ≤ 230 := by exact_mod_cast (show n ≤ 230 by omega)
    norm_num at sd ⊢
    linarith only [sd,p,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e hs.le,hs]
  · apply seven_R_aux (a := 37) hl hr (by norm_num) (by omega)
    have sd := seven_SD (a := 231) (b := 100) (c := 82) (by decide) (by omega : 231 ≤ n)
      (by decide +kernel)
    have e : (n:ℝ) ≤ 250 := by exact_mod_cast (show n ≤ 250 by omega)
    norm_num at sd ⊢
    linarith only [sd,p,mul_le_mul_of_nonneg_right e hp.le,
      mul_le_mul_of_nonneg_right e hs.le,hs]

lemma seven_spectral (hl : 86 ≤ X.card) (hr : X.card ≤ 250)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7) :
    Centre X 7 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,seven_finish hl hx hu hf hc hi ?_⟩
  have e := spectral_boost (by decide) (by omega) (erasure_upper (by omega) hi)
    hu hf hc hx hm (seven_R hl hr)
  have h := seven_P (show 7 ≤ X.card by omega)
  have hs := S_pos (show 7 ≤ X.card by omega)
  rcases le_or_gt X.card 150 with h'|h'
  · left
    linarith only [h,e,hs,mul_le_mul_of_nonneg_right (show (X.card:ℝ) ≤ 150 by exact_mod_cast h') hs.le]
  refine Or.inr (Or.inl ⟨?_,h'⟩)
  linarith only [h,e,hs,mul_le_mul_of_nonneg_right (show (X.card:ℝ) ≤ 250 by exact_mod_cast hr) hs.le]

theorem upper_seven_spectral (hl : 15 ≤ X.card) (hr : X.card ≤ 250) : Upper X 7 := by
  apply upper_induction _ (by decide) hl
  intro Y hs hy hi
  rcases le_or_gt Y.card 85 with h|h
  · exact centre_seven_base hy h hi
  exact seven_spectral h ((card_le_card hs).trans hr) hi

#print axioms upper_seven_spectral
end Furedi.Small

