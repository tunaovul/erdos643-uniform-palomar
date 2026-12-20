module

public import Erdos643Exact.MarkSharp

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Persistence of a lower bound on a ratio after deleting a fixed number of points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local
variable {b d p : ℕ} {a : ℝ}

lemma delete_ratio (hb : d+p ≤ b) (hn : b ≤ n)
    (e : a*(b.choose p:ℝ) ≤ (b-d).choose p) :
    a*(n.choose p:ℝ) ≤ (n-d).choose p := by
  induction n, hn using Nat.le_induction with
  | base => exact e
  | succ n hn ih =>
    have h₁ := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n p)
    have h₂ := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq (n-d) p)
    rw [show n-d+1=n+1-d by omega] at h₂
    simp only [Nat.cast_mul,Nat.cast_sub (show p ≤ n+1 by omega),
      Nat.cast_sub (show p ≤ n+1-d by omega),Nat.cast_sub (show d ≤ n+1 by omega),
      Nat.cast_add,Nat.cast_one] at h₁ h₂
    have hp : (p:ℝ) ≤ n := by exact_mod_cast (show p ≤ n by omega)
    have hq : (d:ℝ)+p ≤ n := by exact_mod_cast (show d+p ≤ n by omega)
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)+1-p by linarith)
    have g : ((n-d).choose p:ℝ) ≤ (n+1-d).choose p :=
      Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
    linarith only [congrArg (fun z => a*z) h₁,h₂,
      mul_le_mul_of_nonneg_right ih (show 0 ≤ (n:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) d)]

lemma single_ratio (hk : 3 ≤ k) (hb : k+(k-2) ≤ b) (hn : b+2 ≤ n)
    (e : 2*a*(b.choose (k-2):ℝ) ≤ ((k-1:ℕ):ℝ)*(b-k).choose (k-2)) :
    2*a*S n k ≤ ((n-1:ℕ):ℝ)*weight (n-2*k) (k-1) := by
  have hp : (0:ℝ) < ((k-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have g := delete_ratio (a := 2*a/((k-1:ℕ):ℝ)) hb (show b ≤ n-2 by omega)
    (by rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ ((k-1:ℕ):ℝ)]; exact e)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp] at g
  have wi := incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ n-1 by omega)
  rw [show k-1-1=k-2 by omega,show n-1-1=n-2 by omega] at wi
  rw [S,weight,Nat.choose_symm_of_eq_add (a := n-2*k) (b := k-2) (by omega),
    show n-2*k+(k-1)-1=n-2-k by omega]
  apply le_of_mul_le_mul_right _ hp
  linarith only [congrArg (fun z => a*z) wi,
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (n-1))]

end Furedi.Small
