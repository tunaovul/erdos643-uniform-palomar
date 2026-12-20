module

public import Erdos643Exact.FourStartRule

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank four through n = 15. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four

lemma four_start (hn : 10 ≤ X.card) (hr : X.card ≤ 15)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) : Centre X 4 := by
  rcases (show 10 ≤ X.card by omega).eq_or_lt with e0|h0
  · refine start_four (Q := 7) (l := 3) hn hi ?_ ?_ ?_ <;>
      rw [show X.card = 10 by omega]
    · norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
    · unfold Start; decide +kernel
    · decide +kernel
  rcases (show 11 ≤ X.card by omega).eq_or_lt with e1|h1
  · refine start_four (Q := 12) (l := 10) hn hi ?_ ?_ ?_ <;>
      rw [show X.card = 11 by omega]
    · norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
    · unfold Start; decide +kernel
    · decide +kernel
  rcases (show 12 ≤ X.card by omega).eq_or_lt with e2|h2
  · refine start_four (Q := 20) (l := 15) hn hi ?_ ?_ ?_ <;>
      rw [show X.card = 12 by omega]
    · norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
    · unfold Start; decide +kernel
    · decide +kernel
  rcases (show 13 ≤ X.card by omega).eq_or_lt with e3|h3
  · refine start_four (Q := 30) (l := 21) hn hi ?_ ?_ ?_ <;>
      rw [show X.card = 13 by omega]
    · norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
    · unfold Start; decide +kernel
    · decide +kernel
  rcases (show 14 ≤ X.card by omega).eq_or_lt with e4|h4
  · refine start_four (Q := 53) (l := 28) hn hi ?_ ?_ ?_ <;>
      rw [show X.card = 14 by omega]
    · norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
    · unfold Start; decide +kernel
    · decide +kernel
  refine start_four (Q := 83) (l := 36) hn hi ?_ ?_ ?_ <;>
    rw [show X.card = 15 by omega]
  · norm_num [QuadStart,secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
  · unfold Start; decide +kernel
  · decide +kernel

end Four
end Furedi.Small
