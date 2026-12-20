module

public import Erdos643Exact.TailCharges

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The diagonal budget and the target, in units of v cubed. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma tail_budget (hn : 200 ≤ n) :
    let x := ((n-1:ℕ):ℝ)
    budgetScore n 1 (x/4) ≤ x^3 := by
  intro x
  have h : (199:ℝ) ≤ x := by unfold x; exact_mod_cast (show 199 ≤ n-1 by omega)
  have hv : 0 < x := by linarith
  have a : (n:ℝ) = x+1 := by
    unfold x; rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]; ring
  have b : ((n-2:ℕ):ℝ) = x-1 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,a]; ring
  have c : (n.choose 2:ℝ) = (x+1)*x/2 := by
    have g := bin2 n
    rw [a] at g
    linarith only [g]
  have d : ((n-2).choose 2:ℝ) = (x-1)*(x-2)/2 := by
    have g := bin2 (n-2)
    rw [b] at g
    linarith only [g]
  rw [budgetScore,c,d,a,show ((n-1:ℕ):ℝ)=x from rfl]
  field_simp
  nlinarith only [h,sq_nonneg x]

lemma tail_size (hn : 200 ≤ n) :
    let x := ((n-1:ℕ):ℝ)
    2*x^3-6*x^2 ≤ 12*(bound n 4:ℝ) ∧ 6*(bound n 4:ℝ) ≤ x^3 := by
  intro x
  have h : (199:ℝ) ≤ x := by unfold x; exact_mod_cast (show 199 ≤ n-1 by omega)
  have a := bin3 (n-1)
  have b : 4*((((n-1)/4):ℕ):ℝ) ≤ x := by
    unfold x; exact_mod_cast (show 4*((n-1)/4) ≤ n-1 by omega)
  rw [show bound n 4 = (n-1).choose 3 + (n-1)/4 from rfl,Nat.cast_add]
  change 6*((n-1).choose 3:ℝ) = x^3-3*x^2+2*x at a
  constructor
  · linarith only [a,h,Nat.cast_nonneg (α := ℝ) ((n-1)/4)]
  linarith only [a,b,h,mul_le_mul_of_nonneg_right h (show 0 ≤ x by linarith)]

lemma tail_hits (hx : 199 ≤ x) (hy : 0 ≤ y) (hz : y ≤ z) (hs : 6*z ≤ x^3) :
    12/x^2*((6*x-12)*y)+12/x^2*((8*(x-1)-12)*(z-y)) ≤ 16*x^2 := by
  have hp : 0 < x := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hp.le,mul_nonneg hp.le hy,hz,hy]

end Furedi.Small.Four
