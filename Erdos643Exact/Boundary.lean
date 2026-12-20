module

public import Erdos643Exact.LargeInter

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The boundary n = 3k+1 in Proposition 13. -/

@[expose] public section

open Finset
namespace Furedi
open Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F H : Finset (Finset V)}
    {k : ℕ} {x : V}

private lemma boundary_inter (hk : 0 < k) (hn : X.card = 3*k)
    (hu : H ⊆ X.powersetCard k) (hc : H.card = 22) :
    ∃ A ∈ H, ∃ T ∈ H, A ≠ T ∧ 3*k < 10*(A ∩ T).card := by
  by_contra! h
  have hi : SmallInter H (3*k/10) := by
    intro A T ha ht ne
    have := h A ha T ht ne
    omega
  have e := hi.cauchy hu
  rw [hc,hn] at e
  norm_num at e
  have h' := Nat.mul_le_mul_left k (show 10*(3*k/10) ≤ 3*k by omega)
  linarith only [e,h',Nat.mul_pos hk hk]

lemma P_boundary (hk : 1 ≤ k) : P (3*k+1) k = ratio k k := by
  have he : J k = bin (k-1) k := by rw [J,bin, show k-1+k = 2*k-1 by omega]
  rw [P, ratio, he, K, Nat.add_sub_cancel, show 3*k = 2*k+k by omega]
  rfl

lemma missing_boundary (hk : 32 ≤ k) (hn : X.card = 3*k+1)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hx : x ∈ X) (hmax : MaxDegree F X x) : (missing X k F x).card ≤ 1 := by
  have hi : ∀ i ∈ X, Upper (X.erase i) k := by
    intro i h
    apply upper_near hk <;> rw [card_erase_of_mem h] <;> omega
  have hle : X.card ≤ k^3 := by
    have h₁ := Nat.pow_le_pow_left hk 2
    have h₂ := Nat.mul_le_mul_right k h₁
    rw [pow_succ]
    norm_num at h₂
    omega
  have hq := middle_centre hk (by omega) (R_middle hk (by omega) hle) hi hu hf hc hx hmax
  rw [hn,P_boundary (by omega)] at hq
  by_contra! hm
  have h := missing_ge_two_weight (by omega) (by omega) hx hu hf hc hm
  have e := outside_eq (by omega) hx hu hc
  obtain ⟨H,hs,cs⟩ := exists_subset_card_eq (show 22 ≤ (outside F x).card by
    rw [e]; exact (show 22 ≤ X.card-2*k+1 by omega).trans (h.trans (Nat.le_add_right _ _)))
  obtain ⟨A,ha,T,ht,ne,hh⟩ := boundary_inter (by omega)
    (by rw [card_erase_of_mem hx]; omega) (hs.trans (outside_sub hu)) cs
  have hw := weight_le_missing (by omega) hx hu hf (hs ha) (hs ht) ne rfl (by omega)
  have h₁ := weight_gt_ratio hk (show 1 ≤ k by omega) le_rfl hh
  have h₂ : weight k (A ∩ T).card ≤ (outside F x).card := by
    rw [e]
    exact (weight_mono_c (by omega) (by omega)).trans (hw.trans (Nat.le_add_right _ _))
  linarith only [h₁,hq,ratio_pos k k,Nat.cast_le (α := ℝ) |>.mpr h₂]

theorem centre_through_boundary (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hn' : X.card ≤ 3*k+1) : Centre X k := by
  rcases hn'.eq_or_lt with he|he
  · intro F hu hf hc
    obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
    exact ⟨x,hx,missing_boundary hk he hu hf hc hx hm⟩
  · exact centre_near hk hn (by omega)

theorem upper_through_boundary (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hn' : X.card ≤ 3*k+1) : Upper X k :=
  upper_of_centre (by omega) hn (centre_through_boundary hk hn hn')

end Furedi
