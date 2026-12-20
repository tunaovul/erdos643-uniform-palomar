module

public import Erdos643Exact.MiddleCentre

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting ordered pairs with common neighbours. This is used on both
sides of (7.1), with opposite orientations of the inclusion relation. -/

@[expose] public section

open Finset
namespace Furedi

variable {α β : Type*} [DecidableEq α] {V : Type*} [DecidableEq V]
    {X W A T : Finset V} {F H : Finset (Finset V)} {k h : ℕ}

def offDiag (H : Finset α) (f : α → α → ℕ) :=
  ∑ A ∈ H, ∑ T ∈ H.erase A, f A T

lemma pair_count (H : Finset α) (U : Finset β) (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    offDiag H (fun A T => (U.filter (fun W => r A W ∧ r T W)).card) =
    ∑ W ∈ U, (H.bipartiteBelow r W).card * ((H.bipartiteBelow r W).card - 1) := by
  have one : ∀ A ∈ H, ∀ W, (∑ T ∈ H.erase A, if r A W ∧ r T W then 1 else 0) =
      (if r A W then (H.bipartiteBelow r W).card - 1 else 0) := by
    intro A ha W
    by_cases h : r A W
    · simp only [h, true_and, ite_true]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have e : (H.erase A).filter (fun T => r T W) = (H.bipartiteBelow r W).erase A := by
        ext
        simp [bipartiteBelow, and_assoc]
      rw [e, card_erase_of_mem (show A ∈ H.bipartiteBelow r W from mem_filter.mpr ⟨ha,h⟩)]
    · simp [h]
  unfold offDiag
  simp_rw [card_eq_sum_ones (s := U.filter _), sum_filter]
  calc
    _ = ∑ A ∈ H, ∑ W ∈ U, if r A W then (H.bipartiteBelow r W).card - 1 else 0 := by
      refine sum_congr rfl fun A ha => ?_
      rw [sum_comm]
      exact sum_congr rfl fun W _ => one A ha W
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun W _ => by rw [← sum_filter, sum_const, smul_eq_mul]; rfl

def inside (H : Finset (Finset V)) (W : Finset V) := H.filter (· ⊆ W)

@[simp] lemma mem_inside : A ∈ inside H W ↔ A ∈ H ∧ A ⊆ W := mem_filter

lemma SmallInter.packing (hu : H ⊆ X.powersetCard k) (hi : SmallInter H h) (W : Finset V) :
    (inside H W).card * k.choose (h+1) ≤ W.card.choose (h+1) := by
  rw [← card_powersetCard, ← Nat.mul_one (W.powersetCard (h+1)).card]
  apply card_mul_le_card_mul (fun A I => I ⊆ A)
  · intro A ha
    obtain ⟨ha, aw⟩ := mem_inside.mp ha
    rw [← (mem_powersetCard.mp (hu ha)).2, ← card_powersetCard]
    apply card_le_card
    intro I hi
    obtain ⟨ia, ci⟩ := mem_powersetCard.mp hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ia.trans aw,ci⟩,ia⟩
  · intro I hi'
    apply le_trans _ (hi.unique (T := I) (by rw [(mem_powersetCard.mp hi').2]; omega))
    exact card_le_card fun A ha => mem_through.mpr
      ⟨(mem_inside.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩

def cliqueSize (k h : ℕ) := (2*k-2-h).choose (k-1-h)

/-- Lemma 11. Counting (h+1)-subsets gives the same bound as permutation averaging. -/
lemma SmallInter.inside_bound (hu : H ⊆ X.powersetCard k) (hi : SmallInter H h)
    (hh : h < k) (hw : W.card = 2*k-1) :
    (inside H W).card * cliqueSize k h ≤ (2*k-1).choose k := by
  have p := hi.packing hu W
  rw [hw] at p
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show h+1 ≤ k by omega))
  rw [Nat.choose_mul (show h+1 ≤ k by omega),
    show 2*k-1-(h+1) = 2*k-2-h by omega, show k-(h+1) = k-1-h by omega,
    Nat.mul_right_comm, cliqueSize]
  exact Nat.mul_le_mul_right _ p

lemma common_unions (hn : 2*k ≤ X.card) (hk : 1 ≤ k) (ha : A ∈ X.powersetCard k)
    (ht : T ∈ X.powersetCard k) :
    ((X.powersetCard (2*k-1)).filter fun W => A ⊆ W ∧ T ⊆ W).card =
      weight (X.card+1-2*k) (A ∩ T).card := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have e : ((X.powersetCard (2*k-1)).filter fun W => A ⊆ W ∧ T ⊆ W) =
      through (X.powersetCard (2*k-1)) (A ∪ T) := by
    ext W
    simp [union_subset_iff]
  rw [e]
  have cs := card_union_add_card_inter A T
  by_cases h : (A ∪ T).card ≤ 2*k-1
  · rw [through, card_filter_powersetCard_subset _ _ _ (union_subset sa st) h, weight,
      show X.card - (A ∪ T).card = X.card+1-2*k+(A ∩ T).card-1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  · have he : through (X.powersetCard (2*k-1)) (A ∪ T) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro W hw
      obtain ⟨hw,s⟩ := mem_through.mp hw
      exact h ((card_le_card s).trans_eq (mem_powersetCard.mp hw).2)
    rw [he,card_empty,weight,Nat.choose_eq_zero_of_lt (by
      have := card_le_card (union_subset sa st)
      omega)]

lemma weight_count (hn : 2*k ≤ X.card) (hk : 1 ≤ k) (hu : H ⊆ X.powersetCard k) :
    offDiag H (fun A T => weight (X.card+1-2*k) (A ∩ T).card) =
      ∑ W ∈ X.powersetCard (2*k-1), (inside H W).card * ((inside H W).card-1) := by
  refine Eq.trans ?_ (pair_count H (X.powersetCard (2*k-1)) (· ⊆ ·))
  exact sum_congr rfl fun A ha => sum_congr rfl fun T ht =>
    (common_unions hn hk (hu ha) (hu (mem_of_mem_erase ht))).symm

end Furedi
