module

public import Erdos643Exact.PureOne

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keeping the intersection with W in the weighted count. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X W A Z : Finset V} {H : Finset (Finset V)}
    {a : V} {k : ℕ}


lemma extensions_exact (hk : 1 ≤ k) (hw : W ⊆ X) (hz : Z ∈ star X (k-1) a) :
    (W \ Z).card ≤ ((star X k a).bipartiteBelow (drops W) Z).card := by
  obtain ⟨hs,hc,ha⟩ := mem_star.mp hz
  apply card_le_card_of_injOn (fun b => insert b Z)
  · intro b hb
    obtain ⟨bw,bz⟩ := mem_sdiff.mp hb
    exact mem_filter.mpr ⟨mem_star.mpr ⟨insert_subset (hw bw) hs,
      by rw [card_insert_of_notMem bz]; omega, mem_insert_of_mem ha⟩,
      b, mem_inter.mpr ⟨mem_insert_self ..,bw⟩, erase_insert bz⟩
  · intro b hb c _ e
    change insert b Z = insert c Z at e
    exact (mem_insert.mp (show b ∈ insert c Z by rw [← e]; simp)).resolve_right
      (mem_sdiff.mp hb).2


lemma exact_share (hk : 2 ≤ k) (hw : W ⊆ X) (ha : a ∉ W) (ha' : a ∈ X) :
    (W.card + 1 : ℝ) * (∑ Z ∈ star X (k-1) a, share W Z) +
      (((X.card-1-W.card).choose (k-1)):ℝ) ≤ (X.card.choose (k-1):ℝ) := by
  have h : (W.card + 1 : ℝ) * (∑ Z ∈ star X (k-1) a, share W Z) ≤
      ((star X k a).filter fun A => (A ∩ W).Nonempty).card +
      ((star X (k-1) a).card : ℝ) := by
    rw [mul_sum,← share_count ha (Subset.refl _),card_eq_sum_ones (star X (k-1) a),
      Nat.cast_sum,← sum_add_distrib]
    refine sum_le_sum fun Z hz => ?_
    have e : (W.card : ℝ) = (W \ Z).card + ((Z ∩ W).card : ℝ) := by
      rw [inter_comm,← Nat.cast_add,card_sdiff_add_card_inter]
    rw [e,add_assoc,add_mul,share,mul_inv_cancel₀ (by positivity), Nat.cast_one]
    gcongr
    exact extensions_exact (by omega) hw hz
  have eq : (star X k a).filter (fun A => ¬ (A ∩ W).Nonempty) = star (X \ W) k a := by
    ext A
    simp only [mem_filter,mem_star,subset_sdiff,disjoint_iff_inter_eq_empty,
      not_nonempty_iff_eq_empty]
    tauto
  have cp := card_filter_add_card_filter_not (s := star X k a) (fun A => (A ∩ W).Nonempty)
  rw [eq,card_star (mem_sdiff.mpr ⟨ha',ha⟩) (by omega),card_sdiff_of_subset hw,
    Nat.sub_right_comm,card_star ha' (by omega)] at cp
  rw [card_star ha' (by omega)] at h
  have hp := Nat.choose_succ_succ (X.card-1) (k-2)
  have := card_pos.mpr (show X.Nonempty from ⟨a,ha'⟩)
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),show (k-2).succ=k-1 by omega] at hp
  have ee : (X.card.choose (k-1) : ℝ) = ((X.card-1).choose (k-1):ℝ) +
      ((X.card-1).choose (k-1-1):ℝ) := by
    rw [hp,show k-1-1=k-2 by omega,Nat.cast_add,add_comm]
  rw [ee,← cp,Nat.cast_add]
  linarith

end Furedi.Local
