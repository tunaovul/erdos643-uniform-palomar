module

public import Erdos643Exact.TailPeak

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Upper bound on the number avoiding two endpoints of a high peak. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma inside_cube (n : ℕ) : 6*(insideCap n:ℝ) ≤ (n:ℝ)^3 := by
  unfold insideCap
  split
  · rename_i h
    change 6*(((n-1).choose 3+(n-1)/4:ℕ):ℝ) ≤ _
    rw [Nat.cast_add]
    have e := bin3_le (n-1)
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at e
    have g : 4*(((n-1)/4:ℕ):ℝ) ≤ n := by
      exact_mod_cast (show 4*((n-1)/4) ≤ n by omega)
    have hn : (8:ℝ) ≤ n := by exact_mod_cast h
    nlinarith only [e,g,hn,sq_nonneg ((n:ℝ)-8)]
  rename_i h
  have g := congrArg (fun m : ℕ => (m:ℝ)) (Nat.choose_succ_right_eq n 3)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ] at g
  have e : ((n-3:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show n-3 ≤ 4 by omega)
  linarith only [g,bin3_le n,
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (n.choose 3))]

lemma fourth_div (hv : 199 ≤ x) (hi : 3*x/5 ≤ y) (hy : y ≤ x)
    (hg : r*y ≤ x^4/24) :
    r ≤ x^3/24+(x-y)*x^2/14 := by
  apply le_of_mul_le_mul_right _ (show 0 < y by linarith)
  have e : 0 ≤ (x-y)*x^2 := mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg _)
  linarith only [hg,mul_le_mul_of_nonneg_right hi e,e,
    mul_le_mul_of_nonneg_right hv e]

lemma avoid_poly (hn : 200 ≤ n) (hw : w ≤ n-3)
    (hi : 3*((n-1:ℕ):ℝ)/5 ≤ (w:ℝ)) :
    let x := ((n-1:ℕ):ℝ)
    (avoidCap n w:ℝ) ≤ x^3/24+(x-w)*x^2/10 := by
  intro x
  have hv : 199 ≤ x := by unfold x; exact_mod_cast (show 199 ≤ n-1 by omega)
  have hy : (w:ℝ) ≤ x := Nat.cast_le.mpr (by omega)
  let t := n-3-w
  have ht : (t:ℝ) ≤ x-w := by
    rw [le_sub_iff_add_le,← Nat.cast_add]
    exact Nat.cast_le.mpr (by unfold t; omega)
  have c := inside_cube t
  have f : 6*(insideCap t:ℝ) ≤ (x-w)*(2*x/5)^2 :=
    (le_trans c (show (t:ℝ)^3 ≤ _ by
      rw [show (t:ℝ)^3 = t*(t:ℝ)^2 by ring]
      exact mul_le_mul ht (pow_le_pow_left₀ (by positivity) (by change 3*x/5 ≤ _ at hi; linarith) 2)
        (sq_nonneg _) (by linarith)))
  let d := ((n-3+1).choose 4-t.choose 4)/(w+1)
  have e : d*w ≤ (n-1).choose 4 := by
    have a : d*(w+1) ≤ (n-3+1).choose 4-t.choose 4 := Nat.div_mul_le_self .. 
    exact (Nat.mul_le_mul_left d (Nat.le_succ _)).trans
      (a.trans ((Nat.sub_le _ _).trans (Nat.choose_le_choose 4 (by omega))))
  have a := Nat.cast_le (α := ℝ) |>.mpr e
  rw [Nat.cast_mul] at a
  have b := fourth_div hv hi hy (r := d) (by
    unfold x
    linarith only [a,bin4_le (n-1)])
  change (((insideCap t+d:ℕ):ℝ)) ≤ _
  rw [Nat.cast_add]
  linarith only [f,b,mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg x)]

end Furedi.Small.Four
