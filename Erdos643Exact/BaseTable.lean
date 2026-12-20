module

public import Erdos643Exact.BaseTest
public import Mathlib.Tactic.IntervalCases

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The 451 sizes from 2k+2 to 3k+1 for ranks 10 through 31. -/

@[expose] public section

open Finset
namespace Furedi.Small

set_option maxRecDepth 2048

private theorem band10 : baseBand 10 = true := by decide +kernel
private theorem band11 : baseBand 11 = true := by decide +kernel
private theorem band12 : baseBand 12 = true := by decide +kernel
private theorem band13 : baseBand 13 = true := by decide +kernel
private theorem band14 : baseBand 14 = true := by decide +kernel
private theorem band15 : baseBand 15 = true := by decide +kernel
private theorem band16 : baseBand 16 = true := by decide +kernel
private theorem band17 : baseBand 17 = true := by decide +kernel
private theorem band18 : baseBand 18 = true := by decide +kernel
private theorem band19 : baseBand 19 = true := by decide +kernel
private theorem band20 : baseBand 20 = true := by decide +kernel
private theorem band21 : baseBand 21 = true := by decide +kernel
private theorem band22 : baseBand 22 = true := by decide +kernel
private theorem band23 : baseBand 23 = true := by decide +kernel
private theorem band24 : baseBand 24 = true := by decide +kernel
private theorem band25 : baseBand 25 = true := by decide +kernel
private theorem band26 : baseBand 26 = true := by decide +kernel
private theorem band27 : baseBand 27 = true := by decide +kernel
private theorem band28 : baseBand 28 = true := by decide +kernel
private theorem band29 : baseBand 29 = true := by decide +kernel
private theorem band30 : baseBand 30 = true := by decide +kernel
private theorem band31 : baseBand 31 = true := by decide +kernel

theorem base_table {k : ℕ} (hk : 10 ≤ k) (ht : k < 32) : baseBand k = true := by
  interval_cases k
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19
  · exact band20
  · exact band21
  · exact band22
  · exact band23
  · exact band24
  · exact band25
  · exact band26
  · exact band27
  · exact band28
  · exact band29
  · exact band30
  · exact band31

theorem upper_through_three {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}
    (hk : 10 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ 3*k+1) : Upper X k := by
  rcases lt_or_ge k 32 with h|h
  · exact upper_base (by omega) hn hn' (base_table hk h)
  · exact upper_through_boundary h hn hn'

#print axioms upper_through_three
end Furedi.Small
