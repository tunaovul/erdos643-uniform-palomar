module

public import Erdos643Exact.RectRange

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Scalar certificates starting at n=18. -/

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
lemma first_18 : FirstCap 18 320 := by
  norm_num [FirstCap,secondMin,budget,E,G,D,Lambda,M,N,S,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_90 : Range 17 90 320 := by
  refine ⟨true,0.19611,726,25.1,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma first_19 : FirstCap 19 431 := by
  norm_num [FirstCap,secondMin,budget,E,G,D,Lambda,M,N,S,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_116 : Range 18 116 431 := by
  refine ⟨true,0.18156,936,28.5,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma first_20 : FirstCap 20 570 := by
  norm_num [FirstCap,secondMin,budget,E,G,D,Lambda,M,N,S,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_147 : Range 19 147 570 := by
  refine ⟨true,0.16903,1183,31.9,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma first_21 : FirstCap 21 740 := by
  norm_num [FirstCap,secondMin,budget,E,G,D,Lambda,M,N,S,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma row_184 : Range 20 184 740 := by
  refine ⟨true,0.15811,1470,35.4,?_⟩
  constructor <;> norm_num [first,second,value,curvature,obstruction,drift,rate,correctionAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

end Four
end Furedi.Small
