module

public import Erdos643Exact.FarPoint

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! PROOF §10. Only the numerical middle range can still require a certificate. -/

@[expose] public section

open Finset
namespace Furedi
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem centre_above_cube (hk : 32 ≤ k) (hn : k^3 < X.card)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) : Centre X k := by
  intro F hu hf hc
  have hv := Local.cube_space hk hn
  rcases le_total X.card (farLimit k) with h|h
  · obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
    have g := far_centre hk hn h (erasure_upper (by omega) hi) hu hf hc hx hm
    refine ⟨x,hx,Local.local_I hk hn hx hu hf hc hi (le_trans ?_ g)⟩
    rw [outside_eq (by omega) hx hu hc,Nat.cast_add]
    gcongr
    simp
  · obtain ⟨x,hx,g⟩ := Columns.far_point hk h hu hf hc hi
    refine ⟨x,hx,Local.local_II hk h hx hu hf hc hi (le_trans ?_ g)⟩
    rw [outside_eq (by omega) hx hu hc,Nat.cast_add]
    gcongr
    simp

theorem upper_from_middle (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card)
    (ht : k < 300 → ∀ n, 3*k+2 ≤ n → n ≤ k^3 → MiddleTest n k) :
    Upper X k := by
  apply upper_induction _ (by omega) hn
  intro Y _ hy hi
  rcases le_or_gt Y.card (k^3) with h|h
  · apply middle_step hk hy h hi
    intro h'
    rcases lt_or_ge k 300 with he|he
    · exact ht he _ h' h
    · exact middle_test_large he h' h
  · exact centre_above_cube hk h hi

theorem upper_ge_300 (hk : 300 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k :=
  upper_from_middle (by omega) hn (by omega)

end Furedi
