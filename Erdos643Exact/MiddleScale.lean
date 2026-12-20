module

public import Erdos643Exact.TraceIncidence

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Power estimates at the natural scale N = n−4. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

namespace Middle
variable {N w u : ℕ} {R D M b t y d e q B C Z I L P : ℝ}

lemma choose_estimate (n k : ℕ) :
    (k.factorial:ℝ)*(n.choose k:ℝ) ≤ (n:ℝ)^k := by
  exact_mod_cast (show k.factorial*n.choose k ≤ n^k by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _)

lemma star_power (hn : 4 ≤ n) : ((n-4:ℕ):ℝ)^4 ≤ 24*S n 5 := by
  have h : (n-4)^4 ≤ (4:ℕ).factorial*(n-1).choose 4 := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simpa only [show n-1+1=n by omega] using Nat.pow_sub_le_descFactorial (n-1) 4
  unfold S
  exact_mod_cast h

lemma small_rest (hn : 106 ≤ n) : (((n-1)/5:ℕ):ℝ) ≤ 0.0001*S n 5 := by
  have h := star_power (show 4 ≤ n by omega)
  have g : (102:ℝ) ≤ ((n-4:ℕ):ℝ) := by exact_mod_cast (show 102 ≤ n-4 by omega)
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) g 3)
    (Nat.cast_nonneg (α := ℝ) (n-4))
  have f : (((n-1)/5:ℕ):ℝ) ≤ ((n-4:ℕ):ℝ) := by exact_mod_cast (show (n-1)/5 ≤ n-4 by omega)
  linarith only [f,e,h,g]

end Middle
end Furedi.Small
