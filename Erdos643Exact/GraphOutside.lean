module

public import Erdos643Exact.GraphQuadratic

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A graph edge outside x meets at most two edges through x. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {r : ℝ} {K G : Finset (Finset V)}

variable {u d p b c e m Z L J : ℝ}

def crossPairs (G K : Finset (Finset V)) := (G ×ˢ K).filter fun p => Disjoint p.1 p.2

lemma cross_pairs_swap (G K : Finset (Finset V)) :
    (crossPairs G K).card = (crossPairs K G).card := by
  rw [crossPairs,crossPairs,card_eq_sum_ones,card_eq_sum_ones (s := filter _ _),
    sum_filter,sum_filter,sum_product,sum_product,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [disjoint_comm]

lemma apart_split (hd : Disjoint G K) (he : G ∪ K ⊆ H) :
    (pairs G).card+2*(crossPairs G K).card ≤ (pairs H).card := by
  have a : Disjoint (pairs G) (crossPairs G K) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact disjoint_left.mp hd (mem_product.mp (mem_filter.mp hp).1).2
      (mem_product.mp (mem_filter.mp hp').1).2
  have b : Disjoint (pairs G ∪ crossPairs G K) (crossPairs K G) := by
    apply disjoint_left.mpr
    intro p hp hp'
    apply disjoint_left.mp hd _ (mem_product.mp (mem_filter.mp hp').1).1
    rcases mem_union.mp hp with t|t <;> exact (mem_product.mp (mem_filter.mp t).1).1
  rw [two_mul,← add_assoc,← card_union_of_disjoint a,cross_pairs_swap G K,
    ← card_union_of_disjoint b]
  apply card_le_card
  have hg := subset_union_left.trans he
  have hk := subset_union_right.trans he
  intro p hp
  rcases mem_union.mp hp with h|h
  · rcases mem_union.mp h with h|h
    · exact mem_filter.mpr ⟨product_subset_product hg hg (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    exact mem_filter.mpr ⟨product_subset_product hg hk (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  exact mem_filter.mpr ⟨product_subset_product hk hg (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma graph_outside (hu : H ⊆ X.powersetCard 2) (x : V) :
    ((pairs (outside H x)).card:ℝ) - (4-2*degree H x)*(outside H x).card ≤
      (pairs H).card := by
  let G := outside H x
  let K := H.filter (x ∈ ·)
  have h (A : Finset V) (ha : A ∈ G) : K.card ≤ (K.filter (Disjoint A)).card + 2 := by
    have g : (K.filter fun T => ¬ Disjoint A T).card ≤ 2 := by
      have c := (mem_powersetCard.mp (hu (mem_outside.mp ha).1)).2
      apply le_trans _ (show A.card*1 ≤ 2 by omega)
      apply meet_bound (fun T hT => not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hT).2)
      intro i hi
      have ne : i ≠ x := by rintro rfl; exact (mem_outside.mp ha).2 hi
      apply le_trans _ ((Local.through_le H (show ({i,x}:Finset V).card = 2 by simp [ne])).trans
        (Local.maxThrough_full hu))
      apply card_le_card
      intro T hT
      obtain ⟨hT,it⟩ := mem_filter.mp hT
      obtain ⟨ht,xt⟩ := mem_filter.mp (mem_filter.mp hT).1
      exact mem_through.mpr ⟨ht,by simp [insert_subset_iff,it,xt]⟩
    exact (card_filter_add_card_filter_not (s := K) (Disjoint A)).symm.le.trans
      (Nat.add_le_add_left g _)
  have e : G.card*K.card ≤ (crossPairs G K).card+G.card*2 := by
    have a := sum_le_sum h
    rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at a
    simpa only [crossPairs,card_eq_sum_ones,sum_filter,sum_product] using a
  have d : Disjoint G K := disjoint_left.mpr fun _ ha hb =>
    (mem_outside.mp ha).2 (mem_filter.mp hb).2
  have b := apart_split d (show G ∪ K ⊆ H from union_subset (filter_subset ..) (filter_subset ..))
  have f := Nat.cast_le (α := ℝ) |>.mpr b
  have f' := Nat.cast_le (α := ℝ) |>.mpr e
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at f f'
  change ((pairs G).card:ℝ)-(4-2*(K.card:ℝ))*G.card ≤ _
  linarith only [f,f']

end Weighted
end Furedi.Small
