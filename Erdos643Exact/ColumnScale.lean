module

public import Erdos643Exact.Tangent

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Pair and triple degrees of rows on the scale used for the column count. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma scale_exact (hk : 5 ≤ k) (hn : k ≤ n) (he : (n:ℝ)*s = n.choose (k-2)) :
    ((n-1:ℕ):ℝ) * ((n-2).choose (k-4):ℝ) =
      (((k-2)*(k-3):ℕ):ℝ) * s ∧
    ((n-1:ℕ):ℝ) * ((n-2:ℕ):ℝ) * ((n-3).choose (k-5):ℝ) =
      (((k-2)*(k-3)*(k-4):ℕ):ℝ) * s := by
  have h₁ := Nat.add_one_mul_choose_eq (n-1) (k-3)
  have h₂ := Nat.add_one_mul_choose_eq (n-2) (k-4)
  have h₃ := Nat.add_one_mul_choose_eq (n-3) (k-5)
  rw [show n-1+1=n by omega,show k-3+1=k-2 by omega] at h₁
  rw [show n-2+1=n-1 by omega,show k-4+1=k-3 by omega] at h₂
  rw [show n-3+1=n-2 by omega,show k-5+1=k-4 by omega] at h₃
  have h₄ : ((n-1).choose (k-3):ℝ) = ((k-2:ℕ):ℝ)*s := by
    have g := congrArg (Nat.cast (R := ℝ)) h₁
    rw [Nat.cast_mul,Nat.cast_mul,← he] at g
    apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega))
    linarith only [g]
  have g := congrArg (Nat.cast (R := ℝ)) h₂
  rw [Nat.cast_mul,Nat.cast_mul,h₄] at g
  have g' := congrArg (Nat.cast (R := ℝ)) h₃
  rw [Nat.cast_mul,Nat.cast_mul] at g'
  simp only [Nat.cast_mul]
  constructor
  · linarith only [g]
  · linarith only [congrArg (fun t : ℝ => ((n-1:ℕ):ℝ)*t) g',
      congrArg (fun t : ℝ => t*((k-4:ℕ):ℝ)) g]

lemma column_scale (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < n)
    (hs : 0 < s) (he : (n:ℝ)*s = n.choose (k-2)) :
    6*((k-1:ℕ):ℝ)^2*((n-2).choose (k-4):ℝ) ≤ k*s ∧
    80*((n-2).choose (k-4):ℝ)*((k-2:ℕ):ℝ)^2 ≤ 11*(k*s) ∧
    2*((k-1:ℕ):ℝ)^4*((n-3).choose (k-5):ℝ) ≤ k*s := by
  have h := tail_table hk ht
  simp only [tailCheck,show k-2-1=k-3 by omega,show k-2-2=k-4 by omega] at h
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  have hv : limit k ≤ n-1 := by omega
  obtain ⟨_,hg,_⟩ := tail_space hk ht hn
  obtain ⟨e,f⟩ := scale_exact (by omega : 5 ≤ k) (by omega) he
  have v : (0:ℝ) < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have v' : (0:ℝ) < ((n-2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have a := Nat.cast_le (α := ℝ) |>.mpr (h₁.trans (Nat.mul_le_mul_left k hv))
  have b := Nat.cast_le (α := ℝ) |>.mpr (h₂.trans (Nat.mul_le_mul_left (11*k) hv))
  have c := Nat.cast_le (α := ℝ) |>.mpr (h₃.trans (Nat.mul_le_mul (Nat.mul_le_mul_left k hv)
    (show limit k - 1 ≤ n-2 by omega)))
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at a b c e f
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ v
    linarith only [mul_le_mul_of_nonneg_right a hs.le,
      congrArg (fun t : ℝ => ((k-1:ℕ):ℝ)^2*t) e]
  · apply le_of_mul_le_mul_left _ v
    linarith only [mul_le_mul_of_nonneg_right b hs.le,
      congrArg (fun t : ℝ => ((k-2:ℕ):ℝ)^2*t) e]
  · apply le_of_mul_le_mul_left _ (mul_pos v v')
    linarith only [mul_le_mul_of_nonneg_right c hs.le,
      congrArg (fun t : ℝ => ((k-1:ℕ):ℝ)^4*t) f]

end Furedi.Small
