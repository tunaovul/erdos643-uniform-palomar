module

public import Erdos643Exact.TermList

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The seven rank-eight sizes still below the intersection lemma. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}


def eightShares (n i : ℕ) :=
  if n = 22 then [12,65,23][i]?.getD 0 else [0,60,40][i]?.getD 0

def eightCheck (n : ℕ) :=
  let z := lowerQ n 8 2
  decide (initial n 8 < den n 8 + (n-1)/8) &&
  decide (nextCap n 8 (initial n 8) < den n 8 + (n-1)/8) &&
  decide (cap n 8 < lowerQ n 8 4) &&
  decide ((n-1)*(8+(z-1)*2) < z*8^2) &&
  (if n ≤ 21 then decide (cap n 8 < lowerQ n 8 3)
    else termList 8 3 (n-16) (n-1) (lowerQ n 8 3) (eightShares n))

lemma eight_checks (hl : 19 ≤ n) (hr : n ≤ 25) : eightCheck n = true := by
  interval_cases n <;> decide +kernel

lemma eight_near (hl : 19 ≤ X.card) (hr : X.card ≤ 25)
    (hi : ∀ i ∈ X, Upper (X.erase i) 8) : Centre X 8 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  by_contra! h
  obtain ⟨i,hg,hh,hs,hq⟩ := peak (by decide) (by omega) hx hu hf hc h
  have e := eight_checks hl hr
  simp only [eightCheck,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨g,h₄⟩,h₂⟩,h₃⟩ := e
  have q := outside_cap (by decide) (by omega) hi hu hf hc hx hm g
  have hle : i < 4 := by
    by_contra! hh
    have he : lowerQ X.card 8 4 ≤ lowerQ X.card 8 i := by
      rw [lowerQ_eq _ _ (by decide),lowerQ_eq _ _ (by omega)]
      exact Nat.add_le_add_right (weight_mono _ hh) _
    exact h₄.not_ge (he.trans (hq.trans q))
  have p := lowerQ_pos (by decide : 1 ≤ 8) (by omega : 2*8+1 ≤ X.card)
  interval_cases i
  · exact h₂.not_ge (avg_test hu hx hs hq (p 2) le_rfl)
  split at h₃
  · exact (of_decide_eq_true h₃).not_ge (hq.trans q)
  exact many_terms (by decide) (by omega) hx hu hf hc hs (by decide) le_rfl le_rfl hq (p 3) h₃

end Furedi.Small
