module

public import Erdos643Exact.SingleCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-seven intersection cutoffs. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma cap73_17 : ∀ n, 17 ≤ n → n ≤ 24 → singleCap n 7 3 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap73_25 : ∀ n, 25 ≤ n → n ≤ 30 → singleCap n 7 3 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap73 : ∀ n, 17 ≤ n → n ≤ 30 → singleCap n 7 3 = true :=
  cap_split cap73_17 <| cap73_25

lemma cap74_31 : ∀ n, 31 ≤ n → n ≤ 36 → singleCap n 7 4 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap74 : ∀ n, 31 ≤ n → n ≤ 36 → singleCap n 7 4 = true :=
  cap74_31

lemma cap75_37 : ∀ n, 37 ≤ n → n ≤ 44 → singleCap n 7 5 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap75_45 : ∀ n, 45 ≤ n → n ≤ 52 → singleCap n 7 5 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap75_53 : ∀ n, 53 ≤ n → n ≤ 60 → singleCap n 7 5 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap75_61 : ∀ n, 61 ≤ n → n ≤ 68 → singleCap n 7 5 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap75_69 : ∀ n, 69 ≤ n → n ≤ 76 → singleCap n 7 5 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap75_77 : ∀ n, 77 ≤ n → n ≤ 84 → singleCap n 7 5 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap75_85 : ∀ n, 85 ≤ n → n ≤ 85 → singleCap n 7 5 = true := by
  intro n hl hr
  rw [le_antisymm hr hl]
  decide +kernel

lemma cap75 : ∀ n, 37 ≤ n → n ≤ 85 → singleCap n 7 5 = true :=
  cap_split cap75_37 <| cap_split cap75_45 <| cap_split cap75_53 <| cap_split cap75_61 <| cap_split cap75_69 <| cap_split cap75_77 <| cap75_85

end Furedi.Small
