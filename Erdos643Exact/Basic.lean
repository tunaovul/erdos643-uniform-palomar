module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite families for the Füredi bound. The ground set need not be the whole type. -/

@[expose] public section

open Finset

namespace Furedi

variable {V : Type*} [DecidableEq V] {X A B C D : Finset V}
    {F H : Finset (Finset V)} {k : ℕ} {x : V}

def bound (n k : ℕ) := (n - 1).choose (k - 1) + (n - 1) / k

/-- The first edge of either decomposition is determined up to swapping. -/
def Admissible (F : Finset (Finset V)) : Prop :=
  ∀ ⦃A B C D⦄, A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    Disjoint A B → Disjoint C D → A ∪ B = C ∪ D → A = C ∨ A = D

lemma Admissible.mono (hF : Admissible F) (hs : H ⊆ F) : Admissible H :=
  fun _ _ _ _ ha hb hc hd => hF (hs ha) (hs hb) (hs hc) (hs hd)

lemma partner_eq (hab : Disjoint A B) (hac : Disjoint A C)
    (hu : A ∪ B = A ∪ C) : B = C := by
  rw [union_comm A, union_comm A C] at hu
  exact (union_sdiff_cancel_right hab.symm).symm.trans <|
    (congrArg (· \ A) hu).trans (union_sdiff_cancel_right hac.symm)

lemma cross_eq (hu : A ∪ B = C ∪ D) (hac : Disjoint A C)
    (h : D.card ≤ A.card) : A = D := by
  apply eq_of_subset_of_card_le _ h
  intro p hp
  have hp' : p ∈ C ∪ D := hu ▸ mem_union_left B hp
  exact (mem_union.mp hp').resolve_left (disjoint_left.mp hac hp)

def star (X : Finset V) (k : ℕ) (x : V) :=
  (X.powersetCard k).filter (x ∈ ·)

@[simp] lemma mem_star : A ∈ star X k x ↔ A ⊆ X ∧ A.card = k ∧ x ∈ A := by
  simp [star, and_assoc]

lemma card_star (hx : x ∈ X) (hk : 1 ≤ k) :
    (star X k x).card = (X.card - 1).choose (k - 1) := by
  simpa [star] using card_filter_powersetCard_subset {x} X k
    (singleton_subset_iff.mpr hx) (by simpa)

def outside (F : Finset (Finset V)) (x : V) := F.filter (x ∉ ·)

@[simp] lemma mem_outside : A ∈ outside F x ↔ A ∈ F ∧ x ∉ A := mem_filter

lemma outside_sub (hF : F ⊆ X.powersetCard k) :
    outside F x ⊆ (X.erase x).powersetCard k := by
  intro A hA
  obtain ⟨ha, hx⟩ := mem_outside.mp hA
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hF ha)
  exact mem_powersetCard.mpr ⟨fun p hp => mem_erase.mpr
    ⟨fun e => hx (e ▸ hp), hs hp⟩, hc⟩

lemma card_matching_union (hH : H ⊆ X.powersetCard k)
    (hd : (H : Set (Finset V)).Pairwise Disjoint) :
    (H.biUnion id).card = H.card * k := by
  rw [card_biUnion (show (H : Set (Finset V)).PairwiseDisjoint id from hd)]
  calc
    _ = ∑ _A ∈ H, k := sum_congr rfl fun _ ha => (mem_powersetCard.mp (hH ha)).2
    _ = _ := by simp

lemma support_sub (hH : H ⊆ X.powersetCard k) : H.biUnion id ⊆ X := by
  intro p hp
  obtain ⟨A, hA, ha⟩ := mem_biUnion.mp hp
  exact (mem_powersetCard.mp (hH hA)).1 ha

lemma matching_bound (hk : 0 < k) (hH : H ⊆ X.powersetCard k)
    (hd : (H : Set (Finset V)).Pairwise Disjoint) : H.card ≤ X.card / k := by
  rw [Nat.le_div_iff_mul_le hk, ← card_matching_union hH hd]
  exact card_le_card (support_sub hH)

end Furedi
