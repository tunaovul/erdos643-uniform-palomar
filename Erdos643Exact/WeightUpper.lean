module

public import Erdos643Exact.PairCounts

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The upper estimate in Lemma 12, in natural numbers. -/

@[expose] public section

open Finset
namespace Furedi

variable {V : Type*} [DecidableEq V] {X W A : Finset V}
    {F : Finset (Finset V)} {k h : ℕ} {x : V}

private abbrev missingPartner (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V)
    (A W : Finset V) := A ⊆ W ∧ (insert x W) \ A ∈ missing X k F x

private lemma inside_missing (hk : 1 ≤ k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hw : W ∈ (X.erase x).powersetCard (2*k-1)) :
    (inside (outside F x) W).card - 1 ≤
      ((outside F x).bipartiteBelow (missingPartner X k F x) W).card := by
  obtain ⟨sw, cw⟩ := mem_powersetCard.mp hw
  obtain ⟨sw, nw⟩ := subset_erase.mp sw
  let I := inside (outside F x) W
  let p := fun A => (insert x W) \ A ∈ F
  have good : (I.filter p).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha T ht
    obtain ⟨ha,fa⟩ := mem_filter.mp ha
    obtain ⟨ht,ft⟩ := mem_filter.mp ht
    obtain ⟨ha,sa⟩ := mem_inside.mp ha
    obtain ⟨ht,st⟩ := mem_inside.mp ht
    obtain ⟨ha,xa⟩ := mem_outside.mp ha
    obtain ⟨ht,xt⟩ := mem_outside.mp ht
    exact (hf.split_unique (W := insert x W) ha ht ⟨sa.trans (subset_insert ..),fa⟩
      ⟨st.trans (subset_insert ..),ft⟩).resolve_right fun e =>
        xa (e.symm ▸ mem_sdiff.mpr ⟨mem_insert_self ..,xt⟩)
  have bad : I.filter (fun A => ¬ p A) ⊆ (outside F x).bipartiteBelow (missingPartner X k F x) W := by
    intro A ha
    obtain ⟨ha,fa⟩ := mem_filter.mp ha
    obtain ⟨ha,sa⟩ := mem_inside.mp ha
    have ca := (mem_powersetCard.mp (outside_sub hu ha)).2
    refine mem_filter.mpr ⟨ha,sa,mem_missing.mpr ⟨mem_star.mpr
      ⟨sdiff_subset.trans (insert_subset hx sw),?_,
        mem_sdiff.mpr ⟨mem_insert_self ..,(mem_outside.mp ha).2⟩⟩,fa⟩⟩
    rw [card_sdiff_of_subset (sa.trans (subset_insert ..)), card_insert_of_notMem nw]
    omega
  apply le_trans _ (card_le_card bad)
  change I.card - 1 ≤ _
  have := card_filter_add_card_filter_not (s := I) p
  omega

private lemma missing_unions (A : Finset V) :
    (((X.erase x).powersetCard (2*k-1)).bipartiteAbove (missingPartner X k F x) A).card ≤
      (missing X k F x).card := by
  apply card_le_card_of_injOn (fun W => (insert x W) \ A)
  · exact fun W hw => (mem_filter.mp hw).2.2
  · intro W hw U hu he
    obtain ⟨hw,sw,_⟩ := mem_filter.mp hw
    obtain ⟨hu,su,_⟩ := mem_filter.mp hu
    have h : insert x W = insert x U :=
      (union_sdiff_of_subset (sw.trans (subset_insert ..))).symm.trans
        ((congrArg (A ∪ ·) he).trans (union_sdiff_of_subset (su.trans (subset_insert ..))))
    have xw := (subset_erase.mp (mem_powersetCard.mp hw).1).2
    have xu := (subset_erase.mp (mem_powersetCard.mp hu).1).2
    simpa [xw,xu] using congrArg (fun Y => Y.erase x) h

lemma excess_inside (hk : 1 ≤ k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) :
    ∑ W ∈ (X.erase x).powersetCard (2*k-1), ((inside (outside F x) W).card - 1) ≤
      (outside F x).card * (missing X k F x).card := by
  apply le_trans (sum_le_sum (fun W hw => inside_missing hk hx hu hf hw))
  rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  exact sum_le_card_nsmul _ _ _ fun A _ => missing_unions A

lemma weight_upper (hk : 1 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hi : SmallInter (outside F x) h) (hh : h < k) :
    cliqueSize k h * offDiag (outside F x) (fun A T => weight (X.card-2*k) (A ∩ T).card) ≤
      (2*k-1).choose k * ((outside F x).card * (missing X k F x).card) := by
  have he := weight_count (show 2*k ≤ (X.erase x).card by rw [card_erase_of_mem hx]; omega)
    hk (outside_sub (x := x) hu)
  rw [card_erase_of_mem hx, Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at he
  rw [he]
  apply le_trans _ (Nat.mul_le_mul_left _ (excess_inside hk hx hu hf))
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro W hw
  rw [← Nat.mul_assoc, Nat.mul_comm (cliqueSize k h)]
  exact Nat.mul_le_mul_right _ (hi.inside_bound (outside_sub hu) hh (mem_powersetCard.mp hw).2)

end Furedi
