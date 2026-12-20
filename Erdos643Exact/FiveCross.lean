module

public import Erdos643Exact.LinearGap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-five crossing and extension parameters. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {i j : ℕ}

lemma five_P (hn : 5 ≤ n) : 630*P n 5 = ((n:ℝ)-5)*S n 5 := by
  have p := P_formula (by decide : 1 ≤ 5) hn
  have h : J 5 = 126 := by norm_num [J,Nat.choose]
  rw [h,Nat.cast_ofNat] at p
  linarith only [p]

lemma five_cross (hn : 42 ≤ X.card) (h₁ : i+1 ≤ X.card) (h₂ : X.card ≤ j+1)
    (pi : 0 < i) (pj : 5 ≤ j) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x ≤ 0.30*S X.card 5)
    (hab : z+4/j < 0.30)
    (ga : ((j:ℝ)-4)/630*(1-5/j)^4 <
      (0.75-4.5*(4/i))*(z+4/j)-0.75*(z+4/j)^2+(4/j)/4)
    (gb : ((j:ℝ)-4)/630*(1-5/j)^4 <
      (0.75-4.5*(4/i))*0.30-0.75*0.30^2+(4/j)/4) :
    surplus X.card 5 F x < z := by
  have hs := S_pos (show 5 ≤ X.card by omega)
  have hv : ((X.card-1:ℕ):ℝ) ≤ j := by exact_mod_cast (show X.card-1 ≤ j by omega)
  have hv' : (i:ℝ) ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show i ≤ X.card-1 by omega)
  have p := five_P (show 5 ≤ X.card by omega)
  have ip : (0:ℝ) < i := Nat.cast_pos.mpr pi
  have jp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  refine cross_sharp (l := 4/j) (u := 4/i) (r := ((j:ℝ)-4)/630) (y := (1-5/j)^4)
    (by decide) (by omega) (erasure_upper (by omega) hi) hx hu hf hc hm hd ?_ ?_ ?_ ?_ hab ?_ ?_
  · norm_num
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
  · norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
    linarith only [ga]
  · norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
    linarith only [gb]

lemma five_H (hn : 42 ≤ n) (h₂ : n ≤ j+1) (pj : 4 ≤ j)
    (he : (1-3/(j:ℝ))^4 ≤ z) : ((n-(5-1)).choose (5-1):ℝ) ≤ z*S n 5 := by
  unfold S
  rw [show n-(5-1)=n-1-3 by omega]
  have hv : ((n-1:ℕ):ℝ) ≤ j := by exact_mod_cast (show n-1 ≤ j by omega)
  have jp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
  apply binom_upper (a := 1-3/j) (by omega) (by omega) _ he
  rw [Nat.cast_ofNat]
  field_simp
  linarith only [hv]

end Furedi.Small

