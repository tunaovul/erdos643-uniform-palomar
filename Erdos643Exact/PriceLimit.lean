module

public import Erdos643Exact.PriceExcess

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Test the total score at each endpoint with denominators cleared. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

variable {p : Prices}

def Prices.totalPrice (p : Prices) (n d E : ℕ) :=
  let v := n-1
  2*v*p.centre + v*(v-1)*p.const + p.point*(6*d)+p.present*((6*v-12)*d)+
    p.outer*((8*(v-1)-12)*(target4 n-d))+p.extra*E

def Prices.limitOK (p : Prices) (n d E : ℕ) :=
  decide ((p.totalPrice n d E + 2*p.half*n*(n-1))*(2*p.half)+
    p.scale^2*fastChoose n 2*fastChoose (n-2) 2 < p.scale*(12*target4 n)*(2*p.half))

lemma Prices.limit_sound (hv : p.rates.valid) (hn : 11 ≤ n) (hd : d ≤ target4 n)
    (h : p.limitOK n d L = true) : p.rates.limit n d L := by
  have hs : (0:ℝ) < p.scale := hv.1
  have hj : (0:ℝ) < p.half := hv.2.1
  have e : (p.totalPrice n d L:ℝ) = p.rates.total n d L := by
    unfold totalPrice Rates.total rates
    dsimp only
    rw [target4_eq] at hd
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_ofNat,
      Nat.cast_sub (by omega : 12 ≤ 6*(n-1)),Nat.cast_sub (by omega : 12 ≤ 8*(n-1-1)),target4_eq]
  rw [limitOK,decide_eq_true_eq] at h
  have g := Nat.cast_lt (α := ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,e,fastChoose_eq,target4_eq] at g
  unfold Rates.limit budgetScore rates
  dsimp only at *
  unfold rates at g
  field_simp
  linarith only [g]

end Furedi.Small.Four
