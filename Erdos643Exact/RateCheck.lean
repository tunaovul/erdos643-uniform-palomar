module

public import Erdos643Exact.LossCheck

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Integer coefficients. The base and linear bounds are scaled,
and the product coefficient is specified by an inverse square. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

structure Prices where
  scale : ℕ
  half : ℕ
  base : ℕ
  linear : ℕ
  pair : ℕ
  centre : ℕ
  const : ℕ
  point : ℕ
  present : ℕ
  outer : ℕ
  extra : ℕ

def Prices.rates (p : Prices) : Rates :=
  ⟨p.scale,p.half,(p.base:ℝ)/p.scale,(p.linear:ℝ)/p.scale,(p.scale:ℝ)^2/(p.pair:ℝ)^2,
   p.centre,p.const,p.point,p.present,p.outer,p.extra⟩

def Prices.floor (p : Prices) (w h : ℕ) :=
  max p.base (max (p.linear*max w h) ((p.pair*(max w h+h)+1)/2))

def Prices.check (p : Prices) (A u i j L : ℕ) :=
  lossOK (2*u+1) ((2*u+i)*p.scale) ((1+j)*p.scale) (2*u*(u+1)*p.scale)
    A (A^2/(A-p.half)+1) p.half L

def Prices.fit (p : Prices) (v w h L : ℕ) :=
  let A := p.floor w h
  p.check A (max (max w h) (v/4)) 0 0 L ||
    (decide (p.scale*w ≤ L) && p.check A (max h (v/4)) 4 (2*w) (L-p.scale*w))

variable {p : Prices}

lemma Prices.check_sound (a : p.check A u i j L = true) :
    ∃ R, p.rates.test u ((i:ℝ)-j) A R L := by
  have g := loss_ok a
  push_cast at g
  refine ⟨((A^2/(A-p.half):ℕ):ℝ)+1,?_⟩
  unfold Rates.test Prices.rates
  dsimp only
  convert g using 2 <;> ring

lemma Prices.floor_sound (hv : p.rates.valid) (hp : 0 < p.pair) (w h : ℕ) :
    let A : ℝ := p.floor w h
    p.rates.base*p.rates.scale ≤ A ∧
    p.rates.linear*max (w:ℝ) h*p.rates.scale ≤ A ∧
    max (w:ℝ) h*h*p.rates.scale^2 ≤ p.rates.prod*A^2 := by
  intro A
  have hs : (0:ℝ) < p.scale := hv.1
  have a : (p.base:ℝ) ≤ A := Nat.cast_le.mpr (le_max_left ..)
  have b : (p.linear:ℝ)*max (w:ℝ) h ≤ A := by
    rw [← Nat.cast_max,← Nat.cast_mul]
    exact Nat.cast_le.mpr (le_max_of_le_right (le_max_left ..))
  have c : (p.pair:ℝ)*(max (w:ℝ) h+h) ≤ 2*A := by
    have e : (p.pair*(max w h+h)+1)/2 ≤ p.floor w h := le_max_of_le_right (le_max_right ..)
    unfold A
    exact_mod_cast (show p.pair*(max w h+h) ≤ 2*p.floor w h by omega)
  unfold Prices.rates
  dsimp only
  refine ⟨by rwa [div_mul_cancel₀ _ hs.ne'],by field_simp; exact b,?_⟩
  have pp : (0:ℝ) < p.pair := by exact_mod_cast hp
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) c 2,
    mul_nonneg (sq_nonneg (p.pair:ℝ)) (sq_nonneg (max (w:ℝ) h-h))]

end Furedi.Small.Four
