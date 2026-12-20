module

public import Erdos643Exact.Intersections

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting disjoint pairs by their unions, PROOF.md §§3–4. -/

@[expose] public section

open Finset
namespace Furedi

variable {V : Type*} [DecidableEq V] {X A B W : Finset V}
    {F : Finset (Finset V)} {k : ℕ} {x : V}

abbrev splits (F : Finset (Finset V)) (A W : Finset V) : Prop := A ⊆ W ∧ W \ A ∈ F

lemma Admissible.split_unique (hf : Admissible F) (ha : A ∈ F) (hb : B ∈ F)
    (hwa : splits F A W) (hwb : splits F B W) : A = B ∨ A = W \ B :=
  hf ha hwa.2 hb hwb.2 disjoint_sdiff_self_right disjoint_sdiff_self_right
    (by rw [union_sdiff_of_subset hwa.1, union_sdiff_of_subset hwb.1])

lemma Admissible.count_splits (hf : Admissible F) (W : Finset V) :
    (F.bipartiteBelow (splits F) W).card ≤ 2 := by
  rcases (F.bipartiteBelow (splits F) W).eq_empty_or_nonempty with he|⟨B,hb⟩
  · simp [he]
  have hs : F.bipartiteBelow (splits F) W ⊆ {B, W \ B} := by
    intro A ha
    obtain ⟨ha, sa⟩ := mem_filter.mp ha
    obtain ⟨hb, sb⟩ := mem_filter.mp hb
    simpa only [mem_insert, mem_singleton] using hf.split_unique ha hb sa sb
  exact (card_le_card hs).trans (by simpa using card_insert_le B {W \ B})

/-- Bound on the number of ordered disjoint pairs. -/
lemma disjoint_count (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    (∑ A ∈ F, (F.filter (Disjoint A)).card) ≤ 2 * X.card.choose (2*k) := by
  let U := X.powersetCard (2*k)
  calc
    _ ≤ ∑ A ∈ F, (U.bipartiteAbove (splits F) A).card := by
      refine sum_le_sum fun A ha => card_le_card_of_injOn (A ∪ ·) ?_ ?_
      · intro B hb
        obtain ⟨hb, hd⟩ := mem_filter.mp hb
        obtain ⟨sa, ca⟩ := mem_powersetCard.mp (hu ha)
        obtain ⟨sb, cb⟩ := mem_powersetCard.mp (hu hb)
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset sa sb, ?_⟩,
          subset_union_left, ?_⟩
        · rw [card_union_of_disjoint hd, ca, cb, two_mul]
        · change (A ∪ B) \ A ∈ F
          rwa [union_comm, union_sdiff_cancel_right hd.symm]
      · intro B hb C hc he
        exact partner_eq (mem_filter.mp hb).2 (mem_filter.mp hc).2 he
    _ = ∑ W ∈ U, (F.bipartiteBelow (splits F) W).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _W ∈ U, 2 := sum_le_sum fun W _ => hf.count_splits W
    _ = _ := by simp [U, card_powersetCard, Nat.mul_comm]

/-- Lemma 6. Nat subtraction automatically gives the vacuous bound if D < m. -/
lemma unions_through (hk : 0 < k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) :
    (outside F x).card * ((X.card - 1 - k).choose (k-1) - (missing X k F x).card)
      ≤ (X.card - 1).choose (2*k-1) := by
  rw [← card_star hx (show 1 ≤ 2*k by omega), ← Nat.mul_one (star X (2*k) x).card]
  apply card_mul_le_card_mul (splits F)
  · intro A ha
    obtain ⟨fa, xa⟩ := mem_outside.mp ha
    obtain ⟨sa, ca⟩ := mem_powersetCard.mp (hu fa)
    let U := through (X.powersetCard (2*k)) (insert x A)
    let G := (star X (2*k) x).bipartiteAbove (splits F) A
    have cu : U.card = (X.card - 1 - k).choose (k-1) := by
      have c : (insert x A).card = k+1 := by rw [card_insert_of_notMem xa, ca]
      unfold U through
      rw [card_filter_powersetCard_subset _ _ _ (insert_subset hx sa) (by omega), c,
        show X.card - (k+1) = X.card - 1 - k by omega, show 2*k - (k+1) = k-1 by omega]
    have aux : ∀ ⦃W⦄, W ∈ U → A ⊆ W :=
      fun _ hw => (subset_insert _ _).trans (mem_through.mp hw).2
    have hbad : (U \ G).card ≤ (missing X k F x).card := by
      apply card_le_card_of_injOn (· \ A)
      · intro W hw
        obtain ⟨hw, nw⟩ := mem_sdiff.mp hw
        have aw := aux hw
        obtain ⟨hw', sw⟩ := mem_through.mp hw
        obtain ⟨s, c⟩ := mem_powersetCard.mp hw'
        have xw := sw (mem_insert_self x A)
        exact mem_missing.mpr ⟨mem_star.mpr ⟨sdiff_subset.trans s,
          by rw [card_sdiff_of_subset aw]; omega, mem_sdiff.mpr ⟨xw,xa⟩⟩,
          fun h => nw (mem_filter.mpr ⟨mem_star.mpr ⟨s,c,xw⟩,aw,h⟩)⟩
      · intro P hp Q hq h
        exact (union_sdiff_of_subset (aux (mem_sdiff.mp hp).1)).symm.trans
          ((congrArg (A ∪ ·) h).trans (union_sdiff_of_subset (aux (mem_sdiff.mp hq).1)))
    have count : U.card ≤ (U \ G).card + G.card := card_le_card_sdiff_add_card
    change _ ≤ G.card
    omega
  · intro W hw
    have xw := (mem_star.mp hw).2.2
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨ha, sa⟩ := mem_filter.mp ha
    obtain ⟨hb, sb⟩ := mem_filter.mp hb
    obtain ⟨fa, xa⟩ := mem_outside.mp ha
    obtain ⟨fb, xb⟩ := mem_outside.mp hb
    exact (hf.split_unique fa fb sa sb).resolve_right fun he =>
      xa (he.symm ▸ mem_sdiff.mpr ⟨xw, xb⟩)

lemma unions_identity (v k : ℕ) :
    v.choose (2*k-1) * (2*k-1).choose k = v.choose k * (v-k).choose (k-1) := by
  rw [Nat.choose_mul (show k ≤ 2*k-1 by omega), show 2*k-1-k = k-1 by omega]

end Furedi
