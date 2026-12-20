module

public import Erdos643Exact.QuadStart

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The first four small variance tests. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}


lemma quad_9 : QuadStart 9 4 3 := by
  norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]

lemma quad_11 : QuadStart 11 5 4 := by
  norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]

lemma quad_12 : QuadStart 12 5 7 := by
  norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]

lemma quad_13 : QuadStart 13 5 11 := by
  norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]

end Furedi.Small
