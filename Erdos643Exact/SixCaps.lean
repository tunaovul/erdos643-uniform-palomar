module

public import Erdos643Exact.SevenBase

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-six intersection cutoffs. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma cap63_16 : ∀ n, 16 ≤ n → n ≤ 23 → singleCap n 6 3 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap63_24 : ∀ n, 24 ≤ n → n ≤ 30 → singleCap n 6 3 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap63 : ∀ n, 16 ≤ n → n ≤ 30 → singleCap n 6 3 = true :=
  cap_split cap63_16 <| cap63_24

lemma cap64_31 : ∀ n, 31 ≤ n → n ≤ 38 → singleCap n 6 4 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap64_39 : ∀ n, 39 ≤ n → n ≤ 46 → singleCap n 6 4 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap64_47 : ∀ n, 47 ≤ n → n ≤ 54 → singleCap n 6 4 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap64_55 : ∀ n, 55 ≤ n → n ≤ 62 → singleCap n 6 4 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap64_63 : ∀ n, 63 ≤ n → n ≤ 70 → singleCap n 6 4 = true := by
  intro n hl hr
  interval_cases n <;> decide +kernel

lemma cap64 : ∀ n, 31 ≤ n → n ≤ 70 → singleCap n 6 4 = true :=
  cap_split cap64_31 <| cap_split cap64_39 <| cap_split cap64_47 <| cap_split cap64_55 <| cap64_63

lemma six_short (hl : 16 ≤ X.card) (hr : X.card ≤ 70)
    (hi : ∀ i ∈ X, Upper (X.erase i) 6) : Centre X 6 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rcases le_or_gt X.card 30 with h|h
  · have hs := singleCap_sound (by decide) (by omega) hi hx hu hf hc hm (cap63 _ hl h)
    exact collision_finish (by decide) (by omega) hx hu hf hc hs (by decide)
      (first_bound (by omega) hx hu hf hc hs (by decide) (by decide) (by decide)) (by omega)
  have hs := singleCap_sound (by decide) (by omega) hi hx hu hf hc hm (cap64 _ h hr)
  exact collision_finish (by decide) (by omega) hx hu hf hc hs (by decide)
    (high_bound (a := 4) (l := 19) (by omega) hx hu hf hc hs (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)) (by omega)

end Furedi.Small
