module

public import Erdos643Exact.Telescope

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! With at least two missing edges, for n ≥ 3k+2 the outside family
has two edges meeting in at least half their points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi
open Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F H : Finset (Finset V)}
    {k i j : ℕ} {x : V}

lemma heavy_telescope (hk : 10 ≤ k) (hn : 3*k+2 ≤ X.card)
    (hi : 3 ≤ i) (hik : i ≤ k) :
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
  have h' := h.trans (mul_le_mul_of_nonneg_right (lossRatio_sum hk hi hik)
    (show 0 ≤ m from Nat.cast_nonneg _))
  rw [sum_ite_eq', ite_eq_left (mem_range.mpr (show 0 < i by omega))] at h'
  unfold m at h'
  exact_mod_cast h'

lemma missing_ge_two_weight (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hm : 2 ≤ (missing X k F x).card) :
    X.card-2*k+1 ≤ (missing X k F x).card := by
  have h : ¬ SmallInter (outside F x) 1 := by
    intro hi
    have := (linear_outside_bound hk hn hx hu hf hi).2 hc.ge
    omega
  unfold SmallInter at h
  push Not at h
  obtain ⟨A,T,ha,ht,ne,h⟩ := h
  have e := weight_le_missing hn hx hu hf ha ht ne rfl (by omega)
  rw [← weight_two]
  exact (weight_mono _ h).trans e

lemma half_intersection (hk : 10 ≤ k) (hn : 3*k+2 ≤ X.card)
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
  have h' := heavy_telescope (F := F) (x := x) hk hn
    (show 3 ≤ i by unfold i; omega) (by unfold i; omega)
  have hr : X.card - 1 < (r+1) * k := by
    rw [← Nat.div_lt_iff_lt_mul (show 0 < k by omega)]
    exact Nat.lt_succ_self _
  rw [Nat.add_mul, one_mul] at hr
  have hm' := missing_ge_two_weight (by omega) (by omega) hx hu hf hc hm
  unfold r at hr
  omega

lemma max_intersection (hu : H ⊆ X.powersetCard k)
    (ht : ∃ A ∈ H, ∃ T ∈ H, A ≠ T ∧ i ≤ (A ∩ T).card) :
    ∃ h, i ≤ h ∧ h < k ∧ SmallInter H h ∧
      ∃ A ∈ H, ∃ T ∈ H, A ≠ T ∧ (A ∩ T).card = h := by
  let pairs := (H ×ˢ H).filter (fun p => p.1 ≠ p.2)
  obtain ⟨A,ha,T,ht,ne,hi⟩ := ht
  have hmem : (A,T) ∈ pairs := mem_filter.mpr ⟨mk_mem_product ha ht,ne⟩
  obtain ⟨⟨U,W⟩,hp,hm⟩ := pairs.exists_max_image (fun p => (p.1 ∩ p.2).card) ⟨_,hmem⟩
  obtain ⟨huw,hn⟩ := mem_filter.mp hp
  obtain ⟨hU,hW⟩ := mem_product.mp huw
  have cu : U.card = k := (mem_powersetCard.mp (hu hU)).2
  have cw : W.card = k := (mem_powersetCard.mp (hu hW)).2
  refine ⟨(U ∩ W).card,hi.trans (hm _ hmem),?_,?_,U,hU,W,hW,hn,rfl⟩
  · by_contra! e
    exact hn ((eq_of_subset_of_card_le inter_subset_left (cu.le.trans e)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (cw.le.trans e)))
  · intro A T ha ht ne
    exact hm (A,T) (mem_filter.mpr ⟨mk_mem_product ha ht,ne⟩)

lemma large_intersection_ten (hk : 10 ≤ k) (hn : 3*k+2 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hm : 2 ≤ (missing X k F x).card) :
    ∃ h, k ≤ 2*h ∧ h < k ∧ SmallInter (outside F x) h ∧
      weight (X.card-2*k) h ≤ (missing X k F x).card := by
  obtain ⟨A,ha,T,ht,ne,hi⟩ := half_intersection hk hn hx hu hf hc hm
  obtain ⟨h,hl,hh,hs,U,hU,W,hW,hne,he⟩ := max_intersection (outside_sub hu)
    ⟨A,ha,T,ht,ne,le_rfl⟩
  exact ⟨h, by omega, hh, hs, weight_le_missing (by omega) hx hu hf hU hW hne he (by omega)⟩

lemma large_intersection (hk : 32 ≤ k) (hn : 3*k+2 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hm : 2 ≤ (missing X k F x).card) :
    ∃ h, k ≤ 2*h ∧ h < k ∧ SmallInter (outside F x) h ∧
      weight (X.card-2*k) h ≤ (missing X k F x).card :=
  large_intersection_ten (by omega) hn hx hu hf hc hm

end Furedi
