module

public import Erdos643Exact.SixMoment

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A rank-six crossing test uniform over an interval. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {i j : ℕ}

lemma six_cross (hn : 74 ≤ X.card) (h₁ : i+1 ≤ X.card) (h₂ : X.card ≤ j+1)
    (pi : 0 < i) (pj : 6 ≤ j) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hm : MaxDegree F X x) (hd : degree F x ≤ 0.45*S X.card 6)
    (hab : z+5/j < 0.45)
    (ga : ((j:ℝ)-5)/2772*(1-6/j)^5 <
      (0.75-5.5*(5/i))*(z+5/j)-0.75*(z+5/j)^2+(5/j)/4)
    (gb : ((j:ℝ)-5)/2772*(1-6/j)^5 <
      (0.75-5.5*(5/i))*0.45-0.75*0.45^2+(5/j)/4) :
    surplus X.card 6 F x < z := by
  have hs := S_pos (show 6 ≤ X.card by omega)
  have hv : ((X.card-1:ℕ):ℝ) ≤ j := by exact_mod_cast (show X.card-1 ≤ j by omega)
  have hv' : (i:ℝ) ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show i ≤ X.card-1 by omega)
  have p := six_P (show 6 ≤ X.card by omega)
  have ip : (0:ℝ) < i := Nat.cast_pos.mpr pi
  have jp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  refine cross_sharp (l := 5/j) (u := 5/i) (r := ((j:ℝ)-5)/2772) (y := (1-6/j)^5)
    (by decide) (by omega) (erasure_upper (by omega) hi) hx hu hf hc hm hd ?_ ?_ ?_ ?_ hab ?_ ?_
  · norm_num
    field_simp
    linarith
  · norm_num
    field_simp
    linarith
  · rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one] at hv
    linarith only [p,mul_le_mul_of_nonneg_right hv hs.le]
  · apply binom_upper (a := 1-6/j) (by omega) (by omega) _ le_rfl
    rw [Nat.cast_ofNat]
    field_simp
    linarith only [hv]
  · norm_num only [show 6-1=5 by decide,Nat.cast_ofNat]
    linarith only [ga]
  · norm_num only [show 6-1=5 by decide,Nat.cast_ofNat]
    linarith only [gb]

lemma six_H (hn : 74 ≤ n) (h₂ : n ≤ j+1) (pj : 4 ≤ j)
    (he : (1-4/(j:ℝ))^5 ≤ z) : ((n-(6-1)).choose (6-1):ℝ) ≤ z*S n 6 := by
  unfold S
  rw [show n-(6-1)=n-1-4 by omega]
  have hv : ((n-1:ℕ):ℝ) ≤ j := by exact_mod_cast (show n-1 ≤ j by omega)
  have jp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  apply binom_upper (a := 1-4/j) (by omega) (by omega) _ he
  rw [Nat.cast_ofNat]
  field_simp
  linarith only [hv]

end Furedi.Small
