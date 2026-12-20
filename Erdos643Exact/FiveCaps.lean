module

public import Erdos643Exact.RepeatCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Intersection bounds up to n=41. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma it5_14 (hl : 14 ≤ n) (hr : n ≤ 16) :
    repeatCap n 5 2 3 (initial n 5) = true := by
  interval_cases n <;> decide +kernel

lemma it5_17 (hl : 17 ≤ n) (hr : n ≤ 17) :
    repeatCap n 5 2 4 (initial n 5) = true := by
  interval_cases n; decide +kernel

lemma it5_18 (hl : 18 ≤ n) (hr : n ≤ 26) :
    repeatCap n 5 3 1 (initial n 5) = true := by
  interval_cases n <;> decide +kernel

lemma it5_27 (hl : 27 ≤ n) (hr : n ≤ 34) :
    repeatCap n 5 3 2 (initial n 5) = true := by
  interval_cases n <;> decide +kernel

lemma it5_35 (hl : 35 ≤ n) (hr : n ≤ 38) :
    repeatCap n 5 3 3 (initial n 5) = true := by
  interval_cases n <;> decide +kernel

lemma it5_39 (hl : 39 ≤ n) (hr : n ≤ 39) :
    repeatCap n 5 3 4 (initial n 5) = true := by
  interval_cases n; decide +kernel

lemma it5_40 (hl : 40 ≤ n) (hr : n ≤ 40) :
    repeatCap n 5 3 5 (initial n 5) = true := by
  interval_cases n; decide +kernel

lemma it5_41 (hn : X.card = 41) (hi : ∀ i ∈ X, Upper (X.erase i) 5)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 5) (hf : Admissible F)
    (hc : F.card = bound X.card 5) (hm : MaxDegree F X x) :
    SmallInter (outside F x) 3 := by
  have hh : 0 < budget 41 5 ∧ ((bound 40 5:ℝ)-43252)*budget 41 5 < secondMin 41 5 := by
    norm_num [secondMin,budget,E,G,D,Lambda,M,N,S,B,bound,Nat.choose_eq_factorial_div_factorial]
  have he := (variance_cap (by decide) (by omega) hi hx hu hf hc hm).1
  rw [hn] at he
  have g : (outside F x).card ≤ 43252 := by
    by_contra! h
    have p : 43252 ≤ ((outside F x).card:ℝ) := by exact_mod_cast h.le
    norm_num only [show 41-1=40 by decide] at he
    linarith only [hh.2,he,mul_le_mul_of_nonneg_right p hh.1.le]
  exact cap_sound_iter (i := 5) (by decide) (by omega) hx hu hf hc g
    (by rw [hn]; decide +kernel)

end Furedi.Small
