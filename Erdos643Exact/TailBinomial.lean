module

public import Erdos643Exact.FourFinite

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Elementary polynomial estimates used from size 200 onward. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma bin2 (n : ℕ) : 2*(n.choose 2:ℝ) = (n:ℝ)^2-n := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast choose_two_double n

lemma bin3 (n : ℕ) : 6*(n.choose 3:ℝ) = (n:ℝ)^3-3*(n:ℝ)^2+2*n := by
  rcases le_or_gt 2 n with e|e
  · have g := congrArg (fun m : ℕ => (m:ℝ)) (Nat.choose_succ_right_eq n 2)
    simp only [Nat.cast_mul,Nat.cast_sub e,Nat.cast_ofNat,Nat.cast_succ] at g
    linarith only [g,bin2 n,congrArg (fun a : ℝ => n*a) (bin2 n)]
  interval_cases n <;> norm_num [Nat.choose]

lemma bin3_le (n : ℕ) : 6*(n.choose 3:ℝ) ≤ (n:ℝ)^3 := by
  rw [bin3]
  nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose 2),bin2 n]

lemma bin3_ge (hv : 199 ≤ v) : 164/1000*(v:ℝ)^3 ≤ (v.choose 3:ℝ) := by
  have a : (199:ℝ) ≤ v := by exact_mod_cast hv
  linarith only [bin3 v,mul_le_mul_of_nonneg_right a (sq_nonneg (v:ℝ)),
    sq_nonneg (v:ℝ),Nat.cast_nonneg (α := ℝ) v]

lemma bin4_le (n : ℕ) : 24*(n.choose 4:ℝ) ≤ (n:ℝ)^4 := by
  have g := congrArg (fun m : ℕ => (m:ℝ)) (Nat.choose_succ_right_eq n 3)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ] at g
  have e : ((n-3:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  linarith only [g,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) (n.choose 3)),
    mul_le_mul_of_nonneg_right (bin3_le n) (Nat.cast_nonneg (α := ℝ) n)]

end Furedi.Small.Four
