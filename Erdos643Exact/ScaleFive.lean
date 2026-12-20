module

public import Erdos643Exact.ExactLimits

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Scale and the exact rank-five degree factors. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {R v i : ℝ}

lemma five_scale (hn : 53 ≤ n) (he : (n:ℝ)*s = n.choose 3) :
    6*s = ((n:ℝ)-1)*(n-2) ∧ 256 ≤ s := by
  have h := Nat.add_one_mul_choose_eq (n-1) 2
  have h' := Nat.add_one_mul_choose_eq (n-2) 1
  rw [show n-1+1=n by omega] at h
  rw [show n-2+1=n-1 by omega,Nat.choose_one_right] at h'
  have g := congrArg (Nat.cast (R := ℝ)) h
  have g' := congrArg (Nat.cast (R := ℝ)) h'
  norm_num [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),← he] at g g'
  have hn' : (53:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 6*s = ((n:ℝ)-1)*(n-2) := by
    have h₁ : ((n-1).choose 2:ℝ) = 3*s := by
      apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by linarith)
      linarith only [g]
    linarith only [h₁,g']
  exact ⟨h₀,by nlinarith only [h₀,hn',sq_nonneg ((n:ℝ)-53)]⟩

lemma five_factors (hn : 53 ≤ n) (he : (n:ℝ)*s = n.choose 3)
    (hi : i ≤ (n:ℝ)-1) (hR : (n:ℝ)-3 ≤ R*(n-1)) (hR' : R ≤ 1) :
    ((n-3).choose 2:ℝ) ≤ (3*R^2)*s ∧ i*((n-4).choose 1:ℝ) ≤ 6*R*s := by
  have h := (five_scale hn he).1
  have hn' : (53:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)-4 ≤ R*(n-2) := by linarith
  have g := Nat.add_one_mul_choose_eq (n-4) 1
  rw [show n-4+1=n-3 by omega,Nat.choose_one_right] at g
  have g' := congrArg (Nat.cast (R := ℝ)) g
  norm_num [Nat.cast_sub (show 3 ≤ n by omega),Nat.cast_sub (show 4 ≤ n by omega)] at g'
  constructor
  · linarith only [g',mul_le_mul hR h₁ (by linarith) (by linarith),
      congrArg (fun u => R^2*u) h]
  · rw [Nat.choose_one_right,Nat.cast_sub (by omega),Nat.cast_ofNat]
    linarith only [mul_le_mul hi h₁ (by linarith) (by linarith),congrArg (fun u => R*u) h]

end Furedi.Small
