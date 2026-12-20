module

public import Erdos643Exact.Ge5
public import Erdos643Exact.FourBase
public import Erdos643Exact.FourTail

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exact extremal size on an arbitrary finite ground set. -/

@[expose] public section

open Finset
namespace Furedi
open Furedi.Small Furedi.Small.Four
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_4 (hk : 4 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  rcases hk.eq_or_lt with rfl|ht
  · apply upper_induction _ (by decide) hn
    intro Y _ hy hi
    rcases le_or_gt Y.card 23 with ha|ha
    · exact centre_four_base hy ha hi
    rcases le_or_gt Y.card 199 with hb|hb
    · exact four_finite ha hb hi
    exact four_tail hb hi
  exact upper_ge_5 ht hn

open scoped Classical in
theorem formula_ge_4 (hk : 4 ≤ k) (hn : 2*k+1 ≤ X.card) :
    ((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_4 hk hn)

#print axioms formula_ge_4
end Furedi
