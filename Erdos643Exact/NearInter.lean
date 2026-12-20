module

public import Erdos643Exact.Endpoints

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The large intersection in §5.4. Four edges force at least 21; 21 suffice
for the second average. This argument works already at k = 32. -/

@[expose] public section

open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F H : Finset (Finset V)}
    {k c : ℕ} {x : V}

lemma four_to_twenty_one (hk : 32 ≤ k) (hn : 2*k+2 ≤ X.card) (hn' : X.card ≤ 3*k)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hq : 4 ≤ (outside F x).card) :
    21 ≤ (outside F x).card := by
  have ht : Nat.choose 4 2 * (6-1) < balanced (4*k) (X.card-1) := by
    have hd : (4*k)/(X.card-1) = 1 := by apply Nat.div_eq_of_lt_le <;> omega
    rw [balanced, Nat.mod_eq_sub_mul_div, hd, show Nat.choose 4 2 = 6 by decide,
      show Nat.choose 1 2 = 0 by decide]
    omega
  have e := outside_balanced (by omega) (by omega) hx hu hf hc hq (by decide) ht
  have h : 21 ≤ weight (X.card-2*k) 6 := by
    rw [weight, Nat.choose_symm_of_eq_add (b := 5) (by omega)]
    exact (show 21 ≤ Nat.choose 7 5 by decide).trans (Nat.choose_le_choose _ (by omega))
  exact h.trans ((Nat.le_add_right _ _).trans e)

lemma twenty_one_inter (hk : 0 < k) (hn : X.card < 3*k)
    (hu : H ⊆ X.powersetCard k) (hc : H.card = 21) :
    ∃ A ∈ H, ∃ T ∈ H, A ≠ T ∧ 3*k < 10*(A ∩ T).card := by
  by_contra! h
  have hi : SmallInter H (3*k/10) := by
    intro A T ha ht ne
    have := h A ha T ht ne
    omega
  have e := hi.cauchy hu
  rw [hc] at e
  have ht := Nat.mul_lt_mul_of_pos_right hn
    (show 0 < 21 * (k + (21-1)*(3*k/10)) by omega)
  have h' := Nat.mul_le_mul_left k (show 10*(3*k/10) ≤ 3*k by omega)
  norm_num at e ht
  linarith only [e, ht, h']

lemma near_outside_small (hk : 32 ≤ k) (hn : 2*k+2 ≤ X.card) (hn' : X.card ≤ 3*k)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k)
    (hupper : ((outside F x).card : ℝ) ≤ 2 * ratio k (X.card - 2*k)) :
    (missing X k F x).card ≤ 1 := by
  by_contra! hm
  have he := outside_eq (by omega) hx hu hc
  rw [floor_two (by omega) hn'] at he
  have hq := four_to_twenty_one hk hn hn' hx hu hf hc (by omega)
  obtain ⟨H,hs,cs⟩ := exists_subset_card_eq hq
  obtain ⟨A,ha,T,ht,ne,h⟩ := twenty_one_inter (by omega)
    (by rw [card_erase_of_mem hx]; omega) (hs.trans (outside_sub hu)) cs
  have hw := weight_le_missing (by omega) hx hu hf (hs ha) (hs ht) ne rfl (by omega)
  exact (weight_gt_ratio hk (c := X.card-2*k) (by omega) (by omega) h).not_ge
    ((Nat.cast_le.mpr (hw.trans (show (missing X k F x).card ≤ (outside F x).card by omega))).trans
      hupper)

end Furedi.Spectral
