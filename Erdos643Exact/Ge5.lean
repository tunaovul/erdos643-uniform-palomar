module

public import Erdos643Exact.FiveBands

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Completion of rank five. -/

@[expose] public section

open Finset
namespace Furedi
open Furedi.Small
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_5 (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  rcases hk.eq_or_lt with rfl|ht
  · apply upper_induction _ (by decide) hn
    intro Y _ hy hi
    rcases le_or_gt Y.card 41 with he|he
    · exact centre_five_base hy he hi
    rcases le_or_gt Y.card 52 with hd|hd
    · exact centre_five_mean he hd hi
    rcases le_or_gt Y.card 105 with hf|hf
    · exact five_finite hd hf hi
    exact five_tail hf hi
  exact upper_ge_6 ht hn

open scoped Classical in
theorem formula_ge_5 (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card) :
    ((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_5 hk hn)

#print axioms formula_ge_5
end Furedi




