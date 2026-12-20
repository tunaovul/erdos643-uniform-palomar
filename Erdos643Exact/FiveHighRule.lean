module

public import Erdos643Exact.FiveCross

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! One interval of the rank-five high-degree test. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local
variable {i j : ℕ} {t a r b M₀ : ℝ}

lemma five_mark (hi₀ : 41 ≤ i) (h₁ : i+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : ((missing X 5 F x).card:ℝ) ≤ M₀*S X.card 5)
    (ha : 0 < a)
    (hw : 2*a*((i-1).choose 3:ℝ) ≤ 4*((i-1-5).choose 3:ℝ))
    (ht : 0 ≤ t) (hb : t*i+1 ≤ b*i)
    (hg : 2*M₀+4*b^3 < a*t) (hj : 0 ≤ r)
    (hd : 1 ≤ r*(1-t)) (h : r+5*t^3 < a) : (missing X 5 F x).card ≤ 1 := by
  apply five_local (by omega) hx hu hf hc
  apply inter_limit (by decide) (by omega) hx hu hf
  refine sharp_test (a := a) (r := 3) (t := t) (b := b) (j := r) (by decide) (by omega)
    hx hu hf hc hi hm ha ?_ (by decide) (by decide) ht ?_ ?_ hj hd ?_
  · apply single_ratio (b := i-1) (by decide) (by omega) (by omega)
    norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
    exact hw
  · have e : (i:ℝ) ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show i ≤ X.card-1 by omega)
    have g : t ≤ b := le_of_mul_le_mul_right (by linarith only [hb])
      (Nat.cast_pos.mpr (by omega) : (0:ℝ) < i)
    linarith only [hb,mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr e)]
  · norm_num [Nat.choose]
    linarith only [hg]
  norm_num
  linarith only [h]

lemma five_linear (hi₀ : 41 ≤ i) (h₁ : i+1 ≤ X.card) (h₂ : X.card ≤ j+1)
    (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hd : z*S X.card 5 ≤ degree F x)
    (ga : ((j:ℝ)-4)/630*(1-5/j)^4 + 0.00004 < (1-z)*((1-16/i)*z-4/i))
    (gb : ((j:ℝ)-4)/630*(1-5/j)^4 + 0.00004 <
      (1-(1-M₀))*((1-16/i)*(1-M₀)-4/i)) :
    ((missing X 5 F x).card:ℝ) ≤ M₀*S X.card 5 := by
  have hs := S_pos (show 5 ≤ X.card by omega)
  have hv : ((X.card-1:ℕ):ℝ) ≤ j := by exact_mod_cast (show X.card-1 ≤ j by omega)
  have hv' : (i:ℝ) ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show i ≤ X.card-1 by omega)
  have p := five_P (show 5 ≤ X.card by omega)
  have ip : 41 ≤ (i:ℝ) := by exact_mod_cast hi₀
  have ip' : (0:ℝ) < i := by linarith
  have jp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  by_contra! h
  refine linear_gap (l := 1-16/i) (u := 4/i) (R := ((j:ℝ)-4)/630) (y := (1-5/j)^4)
    (r := 0.00004) (by decide) (by omega) (erasure_upper (by omega) hi) hx hu hf hc
    ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ga gb
  · field_simp; linarith
  · norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
    field_simp
    linarith
  · norm_num
    field_simp
    linarith
  · rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one] at hv
    linarith only [p,mul_le_mul_of_nonneg_right hv hs.le]
  · apply binom_upper (a := 1-5/j) (by omega) (by omega) _ le_rfl
    rw [Nat.cast_ofNat]
    field_simp
    linarith only [hv]
  · have g : 100000 ≤ S X.card 5 := by
      unfold S
      exact_mod_cast (show 100000 ≤ (41:ℕ).choose 4 by rw [← fastChoose_eq]; decide +kernel).trans
        (Nat.choose_le_choose _ (show 41 ≤ X.card-1 by omega))
    norm_num
    linarith only [g]
  have e := degree_outside F x
  rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
  linarith only [e,h]

end Furedi.Small
