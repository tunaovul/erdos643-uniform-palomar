module

public import Erdos643Exact.RateScan

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Clear denominators in the joint-score constraints. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

variable {p : Prices}

def Prices.valid (p : Prices) :=
  let s := p.scale
  let t := p.linear
  let a := p.base
  let r := p.pair
  decide (0 < s) && decide (0 < t) && decide (0 < p.half) && decide (0 < r) &&
  decide (21*s ≤ a) &&
  decide (6*s^2*t*a+6*s^2*r^2 ≤ r^2*t*a) &&
  decide (2*s^2*t*a+16*s^2*r^2 ≤ r^2*t*a) &&
  decide (16*s^2*a+64*s^2*t ≤ t*a^2)

lemma Prices.valid_sound (hv : p.valid = true) :
    p.rates.valid ∧ 0 < p.pair := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hj⟩,hr⟩,ha⟩,h₁⟩,h₂⟩,h₃⟩ := hv
  have a : 0 < p.base := by omega
  have g₀ := Nat.cast_le (α := ℝ) |>.mpr ha
  have g₁ := Nat.cast_le (α := ℝ) |>.mpr h₁
  have g₂ := Nat.cast_le (α := ℝ) |>.mpr h₂
  have g₃ := Nat.cast_le (α := ℝ) |>.mpr h₃
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at g₀ g₁ g₂ g₃
  unfold rates Rates.valid
  dsimp only
  refine ⟨⟨by positivity,by positivity,by positivity,by positivity,?_,by positivity⟩,hr⟩
  refine ⟨by positivity,?_,?_,?_,(le_div_iff₀ (by positivity)).mpr g₀⟩
  · field_simp
    linarith only [g₁]
  · field_simp
    linarith only [g₂]
  field_simp
  linarith only [g₃]

end Furedi.Small.Four
