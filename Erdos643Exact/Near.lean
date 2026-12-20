module

public import Erdos643Exact.NearLocation

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Proposition 8 for the full range k ≥ 32, without the Part A table. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi
namespace Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k c : ℕ} {x : V}

private lemma near_first (hk : 32 ≤ k) (hn : X.card = 2*k+1) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hq : ((outside F x).card : ℝ) ≤ 1 + 5/9 * E X.card k) :
    (missing X k F x).card = 0 := by
  let q := (outside F x).card
  let m := (missing X k F x).card
  have he : q = m+2 := by
    unfold q m
    rw [outside_eq (by omega) hx hu hc, floor_two (by omega) (by omega)]
  have hq' : q < k := by
    rw [hn] at hq
    have h : (32 : ℝ) ≤ k := by exact_mod_cast hk
    apply Nat.cast_lt (α := ℝ) |>.mp
    unfold q
    linarith only [h, hq, E_first (show 3 ≤ k by omega)]
  have h := unions_through (by omega) hx hu hf
  rw [hn, Nat.add_sub_cancel, show 2*k-k = k by omega,
    Nat.choose_symm (show 1 ≤ k by omega), Nat.choose_one_right,
    Nat.choose_symm (show 1 ≤ 2*k by omega), Nat.choose_one_right] at h
  change q * (k-m) ≤ 2*k at h
  change m = 0
  by_contra hm
  have hmul := Nat.mul_le_mul_right m (show q+1 ≤ k by omega)
  rw [Nat.mul_sub] at h
  rw [he] at h hmul
  rw [Nat.add_mul, Nat.add_mul m 2 m, Nat.sub_le_iff_le_add] at h
  linarith only [h, hmul, show 0 < m by omega]

private lemma near_twice_missing (hk : 32 ≤ k) (hc : 2 ≤ c) (hck : c ≤ k)
    {m : ℝ} (hm : 0 ≤ m) (he : m ≤ 5/9 * E (2*k+c) k) :
    2 * m ≤ D (2*k+c) k := by
  have h₁ := E_estimate (by omega) (by omega) hck
  have h₂ := ratio_le_D hk hc hck
  have h₃ : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have h₄ : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have h₅ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (ratio_pos k c).le)
  linarith only [h₁, h₂, h₅, hm, mul_le_mul_of_nonneg_right h₄ hm,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) c)]

private lemma near_rest (hk : 32 ≤ k) (hn : 2*k+2 ≤ X.card) (hn' : X.card ≤ 3*k)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k)
    (hq : ((outside F x).card : ℝ) ≤ 1 + 5/9 * E X.card k) :
    (missing X k F x).card ≤ 1 := by
  let c := X.card-2*k
  let m := (missing X k F x).card
  let q := (outside F x).card
  have hnc : 2*k+c = X.card := by unfold c; omega
  have he : q = m+2 := by
    unfold q m
    rw [outside_eq (by omega) hx hu hc, floor_two (by omega) hn']
  have hmq : (m : ℝ) ≤ 5/9 * E (2*k+c) k := by
    change (q : ℝ) ≤ _ at hq
    rw [he, Nat.cast_add, Nat.cast_ofNat] at hq
    rw [hnc]
    linarith
  have hm := near_twice_missing hk (by omega) (by omega) (Nat.cast_nonneg m) hmq
  rw [hnc] at hm
  have hD := D_pos (show 2*k ≤ X.card by omega)
  have hP := ratio_eq (show 1 ≤ k by omega) c
  rw [hnc] at hP
  have h := unions_through (by omega) hx hu hf
  have hle : (X.card-1).choose (2*k-1) ≤ X.card.choose (2*k) := by
    conv_rhs => rw [show X.card = X.card-1+1 by omega, Nat.choose_succ_left _ _ (by omega)]
    exact Nat.le_add_right _ _
  have h' : q * ((X.card-1-k).choose (k-1) - m) ≤ X.card.choose (2*k) := h.trans hle
  have hmd : m ≤ (X.card-1-k).choose (k-1) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    change (m : ℝ) ≤ D X.card k
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr := Nat.cast_le (α := ℝ) |>.mpr h'
  rw [Nat.cast_mul, Nat.cast_sub hmd, ← hP] at hr
  change (q : ℝ) * (D X.card k - m) ≤ _ at hr
  apply near_outside_small hk hn hn' hx hu hf hc
  apply le_of_mul_le_mul_right _ hD
  change (q : ℝ) * D X.card k ≤ 2 * ratio k c * D X.card k
  linarith only [hr, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) q)]

end Spectral

open Spectral

theorem centre_near {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}
    (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ 3*k) : Centre X k := by
  intro F hu hf hc
  obtain ⟨x,hx,hq⟩ := near_location hk hn hn' hu hf hc
  refine ⟨x,hx,?_⟩
  rcases hn.eq_or_lt with he|he
  · rw [near_first hk he.symm hx hu hf hc hq]; omega
  · exact near_rest hk he hn' hx hu hf hc hq

theorem upper_near {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}
    (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ 3*k) : Upper X k :=
  upper_of_centre (by omega) hn (centre_near hk hn hn')

end Furedi
