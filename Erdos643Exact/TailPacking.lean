module

public import Erdos643Exact.BaseTable

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Improved heavy remainder counts under a restriction on the largest intersection.
This is the packing argument of EXTENSION_K4 §5.1. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {I E T U : Finset V} {H L : Finset (Finset V)} {i t : ℕ}

lemma tails_union (hu : H ⊆ X.powersetCard k) (hs : SmallInter H h)
    (hi : I.card = i) (ht : T ∈ tails H I) (hw : U ∈ tails H I)
    (hh : h+t < k) (he : (T ∪ U).card ≤ k-i+t) : T = U := by
  obtain ⟨dt,at'⟩ := mem_tails.mp ht
  obtain ⟨du,au⟩ := mem_tails.mp hw
  have ct := (mem_powersetCard.mp (hu at')).2
  have cu := (mem_powersetCard.mp (hu au)).2
  have hik := (card_le_card (show I ⊆ T ∪ I from subset_union_right)).trans_eq ct
  by_cases e : T ∪ I = U ∪ I
  · exact (union_sdiff_cancel_right dt).symm.trans
      ((congrArg (· \ I) e).trans (union_sdiff_cancel_right du))
  have h₁ := hs at' au e
  have h₂ := card_union_add_card_inter (T ∪ I) (U ∪ I)
  rw [show T ∪ I ∪ (U ∪ I) = T ∪ U ∪ I by
    ext; simp only [mem_union]; tauto,card_union_of_disjoint (disjoint_union_left.mpr ⟨dt,du⟩)]
    at h₂
  omega

lemma pack_tails (hu : H ⊆ X.powersetCard k) (hs : SmallInter H h)
    (hi : I.card = i) (hh : h+t < k) (hit : t < i) (hik : i ≤ k)
    (hl : L ⊆ tails H I) (ce : E.card = k-1) (se : ∀ T ∈ L, T ⊆ E) :
    L.card * (k-i+t).choose t ≤ (k-1).choose (i-1) := by
  let j := i-1-t
  have h₁ : L.card * (i-1).choose j ≤ E.card.choose j := by
    rw [← card_powersetCard,← mul_one (E.powersetCard j).card]
    apply card_mul_le_card_mul (fun T J => J ⊆ E \ T)
    · intro T ht
      have et : (E \ T).card = i-1 := by
        rw [card_sdiff_of_subset (se T ht),ce,tail_size hu (hl ht),hi]; omega
      rw [← et,← card_powersetCard]
      exact card_le_card fun J hj => mem_filter.mpr
        ⟨powersetCard_mono sdiff_subset hj,(mem_powersetCard.mp hj).1⟩
    · intro J hj
      obtain ⟨sj,cj⟩ := mem_powersetCard.mp hj
      apply card_le_one.mpr
      intro T ht U hw
      obtain ⟨ht,jt⟩ := mem_filter.mp ht
      obtain ⟨hw,ju⟩ := mem_filter.mp hw
      apply tails_union hu hs hi (hl ht) (hl hw) hh
      have sub : T ∪ U ⊆ E \ J := by
        intro a ha
        refine mem_sdiff.mpr ⟨union_subset (se T ht) (se U hw) ha,fun aj => ?_⟩
        exact (mem_union.mp ha).elim (mem_sdiff.mp (jt aj)).2 (mem_sdiff.mp (ju aj)).2
      apply (card_le_card sub).trans
      rw [card_sdiff_of_subset sj,cj,ce]
      unfold j; omega
  rw [ce] at h₁
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show j ≤ i-1 by unfold j; omega))
  rw [Nat.choose_mul (show j ≤ i-1 by unfold j; omega),
    show k-1-j=k-i+t by unfold j; omega,show i-1-j=t by unfold j; omega]
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ h₁

lemma heavy_packed (hu : F ⊆ X.powersetCard k) (hs : SmallInter (outside F x) h)
    (hi : I.card = i) (hh : h+t < k) (hit : t < i) (hik : i ≤ k) :
    (tails (outside F x) I ∩ heavy X k F x i).card * (k-i+t).choose t *
      weight (X.card-2*k) i ≤ 2*((missing X k F x).card * (k-1).choose (i-1)) := by
  let L := tails (outside F x) I ∩ heavy X k F x i
  let M := missing X k F x
  let w := weight (X.card-2*k) i
  have h₀ : L.card * ((w+1)/2) ≤ ∑ E ∈ M, (L.filter (· ⊆ E)).card := by
    rw [show (∑ E ∈ M, (L.filter (· ⊆ E)).card) = ∑ T ∈ L, (through M T).card by
      simp_rw [through,card_eq_sum_ones,sum_filter]; rw [sum_comm]]
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro T ht
    have e : w ≤ 2*(through M T).card := (mem_filter.mp (mem_inter.mp ht).2).2
    omega
  have h₁ : (∑ E ∈ M, (L.filter (· ⊆ E)).card) * (k-i+t).choose t ≤
      M.card * (k-1).choose (i-1) := by
    rw [sum_mul]
    refine sum_le_card_nsmul _ _ _ fun E he => ?_
    obtain ⟨_,ce,xe⟩ := mem_star.mp (mem_missing.mp he).1
    apply pack_tails (outside_sub hu) hs hi hh hit hik
      ((filter_subset ..).trans inter_subset_left) (E := E.erase x)
      (by rw [card_erase_of_mem xe,ce])
    intro T ht
    obtain ⟨ht,te⟩ := mem_filter.mp ht
    have st := (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp ht).2).1).1
    exact fun p hp => mem_erase.mpr ⟨(mem_erase.mp (st hp)).1,te hp⟩
  change L.card * _ * w ≤ 2*(M.card * _)
  have h₂ := (Nat.mul_le_mul_right _ h₀).trans h₁
  linarith only [h₂,Nat.mul_le_mul_left (L.card * (k-i+t).choose t)
    (show w ≤ 2*((w+1)/2) by omega)]

end Furedi.Small
