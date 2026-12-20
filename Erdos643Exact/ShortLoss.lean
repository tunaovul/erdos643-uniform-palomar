module

public import Erdos643Exact.Ge10

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Incidence erasure from rank five. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {i : ℕ}

lemma small_loss (hk : 5 ≤ k) (ht : k < 10) (hi : i = (k-1)/2) :
    ∑ j ∈ range i, 2*((j : ℝ)+1)*lossRatio k j ≤ (k : ℝ) := by
  subst i
  interval_cases k <;> norm_num [sum_range_succ,lossRatio,bin,Nat.choose]

lemma small_telescope (hk : 5 ≤ k) (ht : k < 10) (hn : 3*k+2 ≤ X.card)
    (hi : i = (k-1)/2) :
    (∑ j ∈ range i, (heavy X k F x (j+1)).card * (j+1)) + (missing X k F x).card ≤
      k * (missing X k F x).card := by
  let m := ((missing X k F x).card : ℝ)
  have aux : ∀ j ∈ range i, ((heavy X k F x (j+1)).card : ℝ) * (j+1) +
      (if j = 0 then m else 0) ≤ 2*((j : ℝ)+1)*lossRatio k j * m := by
    intro j hj
    have hj' := mem_range.mp hj
    by_cases h : j = 0
    · subst j
      simp [card_heavy_one (show 0 < k by omega), m, two_mul]
    rw [ite_eq_right h, add_zero, lossRatio]
    have b := heavy_bound (X := X) (F := F) (x := x) (h := j+1) (by omega) (show j+1 ≤ k by omega)
    have hw := weight_mono_c (show 1 ≤ j+1 by omega) (show k+2 ≤ X.card-2*k by omega)
    have p := Nat.cast_le (α := ℝ) |>.mpr ((Nat.mul_le_mul_left _ hw).trans b)
    rw [Nat.cast_mul, weight_bin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.add_sub_cancel] at p
    have hp := bin_pos (k+2) j
    field_simp
    unfold m
    linarith only [p]
  have h := sum_le_sum aux
  rw [sum_add_distrib, ← sum_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (small_loss hk ht hi)
    (show 0 ≤ m from Nat.cast_nonneg _))
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (show 0 < i by omega))] at h'
  unfold m at h'
  exact_mod_cast h'

lemma small_half (hk : 5 ≤ k) (hu' : k < 10) (hn : 3*k+2 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hm : 2 ≤ (missing X k F x).card) :
    ∃ A ∈ outside F x, ∃ T ∈ outside F x, A ≠ T ∧ k ≤ 2*(A ∩ T).card := by
  by_contra! ht
  let i := (k-1)/2
  let r := (X.card-1)/k
  have hi : SmallInter (outside F x) i := by
    intro A T ha hb hn
    have := ht A ha T hb hn
    unfold i
    omega
  have h := small_inter_count (by omega) hx hu hf hi (by unfold i; omega)
  rw [outside_eq (by omega) hx hu hc, Nat.add_mul, Nat.mul_comm (missing X k F x).card] at h
  have h' := small_telescope (F := F) (x := x) hk hu' hn (i := i) rfl
  have hr : X.card - 1 < (r+1) * k := by
    rw [← Nat.div_lt_iff_lt_mul (show 0 < k by omega)]
    exact Nat.lt_succ_self _
  rw [Nat.add_mul, one_mul] at hr
  have hm' := missing_ge_two_weight (by omega) (by omega) hx hu hf hc hm
  unfold r at hr
  omega

lemma small_large (hk : 5 ≤ k) (ht : k < 10) (hn : 3*k+2 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hm : 2 ≤ (missing X k F x).card) :
    ∃ h, k ≤ 2*h ∧ h < k ∧ SmallInter (outside F x) h ∧
      weight (X.card-2*k) h ≤ (missing X k F x).card := by
  obtain ⟨A,ha,T,ht,ne,hi⟩ := small_half hk ht hn hx hu hf hc hm
  obtain ⟨h,hl,hh,hs,U,hU,W,hW,hne,he⟩ := max_intersection (outside_sub hu)
    ⟨A,ha,T,ht,ne,le_rfl⟩
  exact ⟨h, by omega, hh, hs, weight_le_missing (by omega) hx hu hf hU hW hne he (by omega)⟩

end Furedi.Small
