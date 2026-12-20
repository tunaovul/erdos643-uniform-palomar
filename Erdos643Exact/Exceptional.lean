module

public import Erdos643Exact.Middle

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The large intersection, exceptional points and the extension rule of §8. -/

@[expose] public section

open Finset
namespace Furedi
namespace Local
variable {V : Type*} [DecidableEq V] {X Y A T : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x a b : V}

def exceptional (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) :=
  (X.erase x).filter fun a => {a} ∈ heavy X k F x (k-1)

def regular (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) :=
  X.erase x \ exceptional X k F x

lemma exceptional_sub : exceptional X k F x ⊆ X.erase x := filter_subset _ _
lemma regular_sub : regular X k F x ⊆ X.erase x := sdiff_subset

lemma missing_five (hk : 32 ≤ k) (hn : k^3 < X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : 2 ≤ (missing X k F x).card) :
    weight (X.card-2*k) 5 ≤ (missing X k F x).card := by
  have h := Spectral.cube_lower hk hn
  have h' := Nat.mul_le_mul_left (32*k) hk
  obtain ⟨i,hi,_,_,hw⟩ := large_intersection hk (by omega) hx hu hf hc hm
  exact (weight_mono _ (show 5 ≤ i by omega)).trans hw

lemma regular_light (ha : a ∈ regular X k F x) : {a} ∉ heavy X k F x (k-1) :=
  fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨regular_sub ha,h⟩)

/-- A (k−1)-set in the complement of the centre has at most one extension
to an outside edge by a regular point. -/
lemma extension_unique (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ha : a ∈ regular X k F x) (hb : b ∈ regular X k F x)
    (ay : a ∉ Y) (by' : b ∉ Y)
    (fa : insert a Y ∈ outside F x) (fb : insert b Y ∈ outside F x) : a = b := by
  by_contra ne
  have hne : insert a Y ≠ insert b Y := fun e =>
    (show a ∉ insert b Y by simp [ne,ay]) (e ▸ mem_insert_self ..)
  have cy := (mem_powersetCard.mp (outside_sub hu fa)).2
  rw [card_insert_of_notMem ay] at cy
  have hi : insert a Y ∩ insert b Y = Y := by
    ext p
    simp only [mem_inter, mem_insert]
    grind
  have h₁ : insert a Y \ insert b Y = {a} := by
    ext p
    simp only [mem_sdiff, mem_insert, mem_singleton]
    grind
  have h₂ : insert b Y \ insert a Y = {b} := by
    ext p
    simp only [mem_sdiff, mem_insert, mem_singleton]
    grind
  have h := heavy_diff hn hx hu hf fa fb hne (show (insert a Y ∩ insert b Y).card = k-1 by
    rw [hi]; omega) (by omega)
  rw [h₁,h₂] at h
  exact h.elim (regular_light ha) (regular_light hb)

/-- Counting incidences of a set of points in a family. -/
lemma hits {U : Finset V} {H : Finset (Finset V)} :
    ∑ a ∈ U, deg H a = ∑ A ∈ H, (U ∩ A).card := by
  unfold deg
  simp_rw [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Integer form of (8.1) for every subset of exceptional points. -/
lemma exceptional_count (hk : 3 ≤ k) (hx : x ∈ X) {U : Finset V}
    (hs : U ⊆ exceptional X k F x) :
    U.card * weight (X.card-2*k) (k-1) ≤ 2 * (missing X k F x).card +
      U.card * (U.card-1) * (X.card-3).choose (k-3) := by
  let H := missing X k F x
  have h₁ : U.card * weight (X.card-2*k) (k-1) ≤ 2 * (∑ A ∈ H, (U ∩ A).card) := by
    rw [← hits,mul_sum]
    apply le_trans (b := ∑ _a ∈ U, weight (X.card-2*k) (k-1)) (by simp)
    apply sum_le_sum
    intro a ha
    have hw := (mem_filter.mp (mem_filter.mp (hs ha)).2).2
    simpa [through,deg,H] using hw
  have h₂ : 2 * (∑ A ∈ H, (U ∩ A).card) ≤
      2 * H.card + ∑ A ∈ H, (U ∩ A).card * ((U ∩ A).card-1) := by
    rw [mul_sum, Nat.mul_comm 2 H.card, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro A _
    generalize (U ∩ A).card = d
    rcases d with _|(_|d)
    · decide
    · decide
    · rw [Nat.succ_sub_one]; nlinarith
  have h₃ : (∑ A ∈ H, (U ∩ A).card * ((U ∩ A).card-1)) ≤
      U.card * (U.card-1) * (X.card-3).choose (k-3) := by
    have he := pair_count U H (fun a A => a ∈ A)
    simp only [bipartiteBelow, filter_mem_eq_inter] at he
    rw [← he, offDiag, Nat.mul_assoc]
    apply sum_le_card_nsmul
    intro a ha
    rw [← card_erase_of_mem ha]
    apply sum_le_card_nsmul
    intro b hb
    obtain ⟨ba,hb⟩ := mem_erase.mp hb
    obtain ⟨ax,ha⟩ := mem_erase.mp (exceptional_sub (hs ha))
    obtain ⟨bx,hb⟩ := mem_erase.mp (exceptional_sub (hs hb))
    have cs : ({b,a,x} : Finset V).card = 3 := by simp [ba,bx,ax]
    have hsub : ({b,a,x} : Finset V) ⊆ X :=
      insert_subset hb (insert_subset ha (singleton_subset_iff.mpr hx))
    rw [← cs, ← card_filter_powersetCard_subset _ _ _ hsub (by omega)]
    apply card_le_card
    intro A hA
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hA
    obtain ⟨hu,ca,xa⟩ := mem_star.mp (mem_missing.mp hm).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hu,ca⟩,
      insert_subset hb (insert_subset ha (singleton_subset_iff.mpr xa))⟩
  exact h₁.trans (h₂.trans (Nat.add_le_add_left h₃ _))

end Local
end Furedi
