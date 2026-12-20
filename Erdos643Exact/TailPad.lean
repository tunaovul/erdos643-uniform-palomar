module

public import Erdos643Exact.TailBinomial

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A lower bound for the greedy sum by telescoping a cubic. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma pad_cube (hn : 200 ≤ n) (ht : 2*j ≤ n-7) :
    (((n-1:ℕ):ℝ)-6)^3 - (((n-1:ℕ):ℝ)-6-2*j)^3 ≤ 12*(padSum n j:ℝ) := by
  induction j with
  | zero => simp [padSum]
  | succ j ih =>
    have g := bin2 (n-6-2*j)
    rw [Nat.cast_sub (by omega : 2*j ≤ n-6),Nat.cast_sub (by omega : 6 ≤ n)] at g
    rw [padSum,Nat.cast_add]
    specialize ih (by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at ih ⊢
    push_cast at g ih ⊢
    linarith only [ih,g, sq_nonneg ((n:ℝ)-7-2*j),
      (show 9+2*(j:ℝ) ≤ n by exact_mod_cast (show 9+2*j ≤ n by omega))]

lemma cubic_pad (hv : 199 ≤ x) (hu : 0 ≤ y) (ht : 100*y ≤ 32*x) :
    (y*(49/100*x^2) ≤ ((x-6)^3-(x-6-y)^3)/4) ∧
    (y ≤ 19 → y*(3/5*x^2) ≤ ((x-6)^3-(x-6-y)^3)/4) := by
  have e : (94/100)*x^2 ≤ (x-6)^2 := by
    nlinarith only [hv,sq_nonneg (x-199)]
  have f : 3*x*y-y^2 ≤ 86/100*x^2 := by
    nlinarith only [sq_nonneg x, mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ 268*x-100*y by linarith)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left e hu,mul_le_mul_of_nonneg_left f hu,sq_nonneg y]
  intro hy
  have a : 10*y ≤ x := by linarith
  linarith only [mul_le_mul_of_nonneg_left e hu,mul_le_mul_of_nonneg_left a
    (show 0 ≤ x*y from mul_nonneg (by linarith) hu),
    sq_nonneg y,show 0 ≤ y^3 by positivity,show 0 ≤ y*x^2 by positivity]

end Furedi.Small.Four
