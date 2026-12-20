module

public import Erdos643Exact.Lower
public import Mathlib.Data.Finset.Lattice.Fold

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Reduction of the maximum to a universal upper bound. -/

@[expose] public section

open Finset
namespace Furedi

variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

def Upper (X : Finset V) (k : ℕ) : Prop :=
  ∀ F ⊆ X.powersetCard k, Admissible F → F.card ≤ bound X.card k

/-- Any filter agreeing with admissibility on the uniform families can be used. -/
theorem sup_eq_iff_upper (hk : 0 < k) (hn : 0 < X.card)
    {P : Finset (Finset V) → Prop} [DecidablePred P]
    (hP : ∀ F ⊆ X.powersetCard k, P F ↔ Admissible F) :
    (((X.powersetCard k).powerset.filter P).sup card = bound X.card k) ↔ Upper X k := by
  have hm : ∀ F, F ∈ (X.powersetCard k).powerset.filter P ↔
      F ⊆ X.powersetCard k ∧ Admissible F := by
    intro F
    rw [mem_filter, mem_powerset]
    exact and_congr_right (hP F)
  constructor
  · intro he F hF ha
    rw [← he]
    exact le_sup (f := card) ((hm F).mpr ⟨hF, ha⟩)
  · intro h
    apply le_antisymm
    · exact Finset.sup_le fun F hf => (hm F).mp hf |>.elim (h F)
    · obtain ⟨F, hF, ha, hc⟩ := lower X hk hn
      rw [← hc]
      exact le_sup (f := card) ((hm F).mpr ⟨hF, ha⟩)

/-- For the numerical theorem it suffices to rule out a family of size M+1. -/
theorem upper_of_no_succ
    (h : ∀ F ⊆ X.powersetCard k, Admissible F → F.card = bound X.card k + 1 → False) :
    Upper X k := by
  intro F hF ha
  by_contra! ht
  obtain ⟨G, hs, hc⟩ := exists_subset_card_eq ht
  exact h G (hs.trans hF) (ha.mono hs) hc

end Furedi
