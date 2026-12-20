module

public import Erdos643Exact.HitCheck

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combine lower bounds for the two hit counts and their sum. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

variable {p : Prices}

def Prices.quote (p : Prices) (n hi w B i j : ℕ) :=
  let b := max B (i+j)
  let c := min p.present p.outer
  p.const + p.point*w + c*b + (p.present-c)*i + (p.outer-c)*j +
    p.extra*(b+target4 (n-1)-(target4 n+hi))

lemma Prices.quote_mono (p : Prices) (n hi : ℕ) (hw : x ≤ w)
    (hB : b ≤ P+Q) (hi' : i ≤ P) (hj' : j ≤ Q) :
    (p.quote n hi x b i j:ℝ) ≤ p.rates.price n hi w P Q := by
  let c := min p.present p.outer
  let B := max b (i+j)
  have a : B ≤ P+Q := max_le hB (Nat.add_le_add hi' hj')
  have e : c*B+(p.present-c)*i+(p.outer-c)*j ≤ p.present*P+p.outer*Q := by
    have g := Nat.mul_le_mul_left c a
    have p₁ := Nat.mul_le_mul_left (p.present-c) hi'
    have p₂ := Nat.mul_le_mul_left (p.outer-c) hj'
    simp only [Nat.sub_mul] at p₁ p₂ ⊢
    rw [Nat.mul_add] at g
    have e₁ := Nat.mul_le_mul_right P (show c ≤ p.present from min_le_left ..)
    have e₂ := Nat.mul_le_mul_right Q (show c ≤ p.outer from min_le_right ..)
    omega
  have u : p.const+p.point*x+c*B+(p.present-c)*i+(p.outer-c)*j ≤
      p.const+p.point*w+p.present*P+p.outer*Q := by
    have := Nat.mul_le_mul_left p.point hw
    omega
  have g : ((B+target4 (n-1)-(target4 n+hi):ℕ):ℝ) ≤
      max 0 ((P:ℝ)+Q-baseline n-hi) := by
    rcases le_or_gt (target4 n+hi) (B+target4 (n-1)) with f|f
    · rw [Nat.cast_sub f,target4_eq,target4_eq,Nat.cast_add,Nat.cast_add,baseline]
      apply le_max_of_le_right
      have a' := Nat.cast_le (α := ℝ) |>.mpr a
      rw [Nat.cast_add] at a'
      linarith only [a']
    rw [Nat.sub_eq_zero_of_le f.le,Nat.cast_zero]
    exact le_max_left ..
  have u' := Nat.cast_le (α := ℝ) |>.mpr u
  conv_rhs at u' => simp only [Nat.cast_add,Nat.cast_mul]
  unfold Prices.quote Rates.price Prices.rates
  dsimp only
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add u' (mul_le_mul_of_nonneg_left g (by positivity))

end Furedi.Small.Four
