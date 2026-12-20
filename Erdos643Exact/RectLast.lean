module

public import Erdos643Exact.RectRange

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Scalar certificates starting at n=22. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

open Rect
variable {a b c d e g l u z : ℝ}

set_option maxHeartbeats 1200000
lemma first_22 : FirstCap 22 959 := by
  norm_num [FirstCap,secondMin,budget,E,G,D,Lambda,M,N,S,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_230 : Range 21 230 575 := by
  refine ⟨true,0.14852,1800,39,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_575 : Range 21 575 959 := by
  refine ⟨false,0.14852,1800,24.6,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma first_23 : FirstCap 23 1222 := by
  norm_num [FirstCap,secondMin,budget,E,G,D,Lambda,M,N,S,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_283 : Range 22 283 733 := by
  refine ⟨true,0.14002,2176,42.7,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_733 : Range 22 733 1222 := by
  refine ⟨false,0.14002,2176,23.4,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

end Four
end Furedi.Small
