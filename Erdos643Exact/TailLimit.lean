module

public import Erdos643Exact.TailBudget

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The total price is strictly below the score required of a counterexample. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma high_limit (hn : 200 ≤ n) (hd : 10*y ≤ 7*((n-1).choose 3:ℝ)) :
    (farRates (n-1:ℕ) (68/100) (34/100) 0).limit n y z := by
  let x := ((n-1:ℕ):ℝ)
  have hv : 199 ≤ x := by unfold x; exact_mod_cast (show 199 ≤ n-1 by omega)
  have hp : 0 < x := by linarith
  have e : 0 < x^2 := by positivity
  have a := tail_budget hn
  have b := (tail_size hn).1
  have c := bin3_le (n-1)
  have g := mul_le_mul_of_nonneg_right hv e.le
  unfold Rates.limit Rates.total farRates
  dsimp only
  rw [Nat.cast_sub (by omega : 1 ≤ n-1),Nat.cast_one]
  simp only [zero_div,zero_mul,add_zero]
  unfold x at *
  linarith only [a,b,c,g,e,hd]

lemma low_limit (hn : 200 ≤ n) (hy : 0 ≤ y) (hd : y ≤ bound n 4) :
    (farRates (n-1:ℕ) (864/1000) 0 12).limit n y z := by
  let x := ((n-1:ℕ):ℝ)
  have hv : 199 ≤ x := by unfold x; exact_mod_cast (show 199 ≤ n-1 by omega)
  have hp : 0 < x := by linarith
  have e : 0 < x^2 := by positivity
  have a := tail_budget hn
  have b := (tail_size hn).1
  have c := tail_hits hv hy hd (tail_size hn).2
  have g := mul_le_mul_of_nonneg_right hv e.le
  unfold Rates.limit Rates.total farRates
  dsimp only
  rw [Nat.cast_sub (by omega : 1 ≤ n-1),Nat.cast_one]
  simp only [zero_mul,add_zero]
  unfold x at *
  linarith only [a,b,c,g,e]

end Furedi.Small.Four
