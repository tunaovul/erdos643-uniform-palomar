module

public import Erdos643Exact.Traces
public import Mathlib.Data.Finset.Prod

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Small intersections and reduction to finding a centre (PROOF.md §§2–3). -/

@[expose] public section

open Finset
namespace Furedi

variable {V : Type*} [DecidableEq V] {X A B T : Finset V}
    {F H : Finset (Finset V)} {k i h : ℕ} {x p : V}

def incidences (H : Finset (Finset V)) := H.biUnion fun A => {A} ×ˢ A

@[simp] lemma mem_incidences : (A, p) ∈ incidences H ↔ A ∈ H ∧ p ∈ A := by
  simp [incidences]

lemma card_incidences (hu : H ⊆ X.powersetCard k) : (incidences H).card = H.card * k := by
  have hd : (H : Set (Finset V)).PairwiseDisjoint fun A => ({A} : Finset _) ×ˢ A := by
    intro A _ B _ hn
    exact disjoint_left.mpr fun z ha hb =>
      hn ((mem_singleton.mp (mem_product.mp ha).1).symm.trans (mem_singleton.mp (mem_product.mp hb).1))
  rw [incidences, card_biUnion hd]
  calc
    _ = ∑ _A ∈ H, k := sum_congr rfl fun A ha => by
      rw [card_product, card_singleton, one_mul, (mem_powersetCard.mp (hu ha)).2]
    _ = _ := by simp

def SmallInter (H : Finset (Finset V)) (i : ℕ) :=
  ∀ ⦃A B⦄, A ∈ H → B ∈ H → A ≠ B → (A ∩ B).card ≤ i

lemma SmallInter.unique (hi : SmallInter H i) (ht : i < T.card) :
    (through H T).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha, ta⟩ := mem_through.mp ha
  obtain ⟨hb, tb⟩ := mem_through.mp hb
  by_contra hn
  exact ht.not_ge ((card_le_card (subset_inter ta tb)).trans (hi ha hb hn))

private def cuts (H : Finset (Finset V)) (T : Finset V) :=
  (through H T).biUnion fun A => {A} ×ˢ (A \ T)

private lemma mem_cuts (ha : A ∈ H) (hp : p ∈ A) (hs : T ⊆ A) (hn : p ∉ T) :
    (A, p) ∈ cuts H T :=
  mem_biUnion.mpr ⟨A, mem_through.mpr ⟨ha, hs⟩,
    mk_mem_product (mem_singleton_self _) (mem_sdiff.mpr ⟨hp, hn⟩)⟩

private lemma cuts_bound (hu : H ⊆ X.powersetCard k) (hi : SmallInter H i)
    (ht : T.card = k-h) (hh : h ≤ i) (hik : 2*i < k) :
    (cuts H T).card ≤ h := by
  calc
    _ ≤ (through H T).card * h := by
      apply card_biUnion_le_card_mul
      intro A hA
      obtain ⟨ha, ta⟩ := mem_through.mp hA
      rw [card_product, card_singleton, one_mul, card_sdiff_of_subset ta,
        (mem_powersetCard.mp (hu ha)).2]
      omega
    _ ≤ 1 * h := Nat.mul_le_mul_right _ (hi.unique (by omega))
    _ = h := one_mul _

/-- The incidence inequality of Lemma 5, before replacing the heavy set counts
by their bounds. Here j runs from 0 to i−1 and the intersection size is j+1. -/
lemma small_inter_count (hn : 2*k+1 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hi : SmallInter (outside F x) i) (hik : 2*i < k) :
    (outside F x).card * k ≤ X.card - 1 +
      ∑ j ∈ range i, (heavy X k F x (j+1)).card * (j+1) := by
  let H := outside F x
  let R := fun j => (heavy X k F x (j+1)).biUnion (cuts H)
  let bad := (range i).biUnion R
  have hb : bad.card ≤ ∑ j ∈ range i, (heavy X k F x (j+1)).card * (j+1) := by
    refine card_biUnion_le.trans (sum_le_sum fun j hj => ?_)
    refine card_biUnion_le_card_mul _ _ _ fun T ht => ?_
    exact cuts_bound (outside_sub hu) hi (mem_powersetCard.mp (mem_filter.mp ht).1).2
      (mem_range.mp hj) hik
  have cut : ∀ ⦃A B : Finset V⦄ ⦃p : V⦄, A ∈ H → p ∈ A → p ∈ B →
      (A ∩ B).card ≤ i → A \ B ∈ heavy X k F x (A ∩ B).card → (A,p) ∈ bad := by
    intro A B p ha pa pb hi' ht
    have pos := card_pos.mpr (show (A ∩ B).Nonempty from ⟨p, mem_inter.mpr ⟨pa,pb⟩⟩)
    refine mem_biUnion.mpr ⟨(A ∩ B).card - 1, mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨A \ B, ?_, mem_cuts ha pa sdiff_subset (by simp [pb])⟩⟩
    rwa [Nat.sub_add_cancel pos]
  have hgood : (incidences H \ bad).card ≤ (X.erase x).card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨A,p⟩ hp
      obtain ⟨ha, pa⟩ := mem_incidences.mp (mem_sdiff.mp hp).1
      exact (mem_powersetCard.mp (outside_sub hu ha)).1 pa
    · rintro ⟨A,p⟩ ha ⟨B,q⟩ hb (he : p = q)
      subst q
      obtain ⟨ha, na⟩ := mem_sdiff.mp ha
      obtain ⟨hb, nb⟩ := mem_sdiff.mp hb
      obtain ⟨ha, pa⟩ := mem_incidences.mp ha
      obtain ⟨hb, pb⟩ := mem_incidences.mp hb
      by_cases e : A = B
      · rw [e]
      have pos := card_pos.mpr (show (A ∩ B).Nonempty from ⟨p, mem_inter.mpr ⟨pa,pb⟩⟩)
      rcases heavy_diff hn hx hu hf ha hb e rfl pos with t|t
      · exact (na (cut ha pa pb (hi ha hb e) t)).elim
      · exact (nb (cut hb pb pa (hi hb ha (Ne.symm e)) (by rwa [inter_comm]))).elim
  rw [card_erase_of_mem hx] at hgood
  rw [← card_incidences (outside_sub hu)]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hgood hb)

/-- The i=1 case is sharp because each missing trace accounts for only one deletion. -/
lemma linear_outside (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hi : SmallInter (outside F x) 1) :
    (outside F x).card * k ≤ X.card - 1 + (missing X k F x).card := by
  simpa [card_heavy_one (show 0 < k by omega)] using small_inter_count hn hx hu hf hi (by omega)

lemma linear_outside_bound (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hi : SmallInter (outside F x) 1) :
    F.card ≤ bound X.card k ∧
      (bound X.card k ≤ F.card → (missing X k F x).card ≤ 1) := by
  let m := (missing X k F x).card
  let r := (X.card - 1) / k
  have hk' : 0 < k := by omega
  have hv : X.card - 1 < (r + 1) * k := by
    rw [← Nat.div_lt_iff_lt_mul hk']
    exact Nat.lt_succ_self _
  have h := linear_outside hk hn hx hu hf hi
  have he := card_balance hk' hx hu
  unfold bound
  constructor
  · by_contra! hh
    have hq : m + (r + 1) ≤ (outside F x).card := by unfold m r; omega
    have hmul := (Nat.mul_le_mul_right k hq).trans h
    rw [Nat.add_mul] at hmul
    have hm : m ≤ m * k := Nat.le_mul_of_pos_right m hk'
    change m * k + (r + 1) * k ≤ X.card - 1 + m at hmul
    omega
  · intro hh
    have hq : m + r ≤ (outside F x).card := by unfold m r; omega
    have hmul := (Nat.mul_le_mul_right k hq).trans h
    rw [Nat.add_mul] at hmul hv
    change m * k + r * k ≤ X.card - 1 + m at hmul
    change m ≤ 1
    by_contra! hm
    have a := Nat.mul_le_mul_right (k-1) (show 2 ≤ m by omega)
    rw [Nat.mul_sub m, Nat.mul_one] at a
    omega

lemma small_missing_bound (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hm : (missing X k F x).card ≤ 1) :
    F.card ≤ bound X.card k := by
  suffices SmallInter (outside F x) 1 from (linear_outside_bound hk hn hx hu hf this).1
  intro A B ha hb hne
  by_contra! h
  have h' := weight_le_missing hn hx hu hf ha hb hne rfl (by omega)
  have h'' := (weight_mono _ h).trans (h'.trans hm)
  rw [weight_two] at h''
  omega

def Centre (X : Finset V) (k : ℕ) : Prop :=
  ∀ F ⊆ X.powersetCard k, Admissible F → F.card = bound X.card k →
    ∃ x ∈ X, (missing X k F x).card ≤ 1

/-- Numerical conclusion of Lemmas 3–4. A centre for any M-edge subfamily
also has at most one missing edge in the original family. -/
theorem upper_of_centre (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hc : Centre X k) :
    Upper X k := by
  intro F hu hf
  rcases le_total F.card (bound X.card k) with h|h
  · exact h
  obtain ⟨G, hs, hg⟩ := exists_subset_card_eq h
  obtain ⟨x, hx, hm⟩ := hc G (hs.trans hu) (hf.mono hs) hg
  exact small_missing_bound hk hn hx hu hf ((card_le_card (missing_anti hs)).trans hm)

end Furedi
