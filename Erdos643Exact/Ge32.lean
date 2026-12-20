module

public import Erdos643Exact.Assembly
public import Erdos643Exact.PartB

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The Füredi formula on arbitrary finite ground sets, for k ≥ 32. -/

@[expose] public section

open Finset
namespace Furedi
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_32 (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k :=
  upper_from_middle hk hn fun ht _ hl hr => Spectral.middle_test_finite hk ht hl hr

open scoped Classical in
theorem formula_ge_32 (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card) :
    (((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k) :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_32 hk hn)

#print axioms formula_ge_32
end Furedi
