module

public import Erdos643Exact.LocalCases

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Weighted double counting for (8.2). Fix an exceptional point a.
We count traces still containing a after deleting a regular point b. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X W A Z : Finset V} {H : Finset (Finset V)}
    {a : V} {k : ℕ}

abbrev drops (W A Z : Finset V) := ∃ b ∈ A ∩ W, A.erase b = Z

def share (W Z : Finset V) : ℝ := ((Z ∩ W).card + 1 : ℝ)⁻¹

lemma sum_drops (ha : a ∉ W) (hA : A ∈ star X k a) :
    ∑ Z ∈ (star X (k-1) a).bipartiteAbove (drops W) A, share W Z =
      ∑ _b ∈ A ∩ W, ((A ∩ W).card : ℝ)⁻¹ := by
  symm
  apply sum_bij fun b _ => A.erase b
  · intro b hb
    obtain ⟨hs,hc,ha'⟩ := mem_star.mp hA
    obtain ⟨ba,bw⟩ := mem_inter.mp hb
    refine mem_filter.mpr ⟨mem_star.mpr ⟨(erase_subset ..).trans hs,
      by rw [card_erase_of_mem ba,hc], mem_erase.mpr ⟨?_,ha'⟩⟩, b,hb,rfl⟩
    exact fun e => ha (e ▸ bw)
  · intro b hb c _ he
    by_contra ne
    have h : b ∈ A.erase c := mem_erase.mpr ⟨ne,(mem_inter.mp hb).1⟩
    rw [← he] at h
    exact notMem_erase _ _ h
  · intro Z hz
    obtain ⟨b,hb,e⟩ := (mem_filter.mp hz).2
    exact ⟨b,hb,e⟩
  · intro b hb
    have e : A.erase b ∩ W = (A ∩ W).erase b := by ext; simp
    have he := card_erase_add_one hb
    rw [share,e,← Nat.cast_one,← Nat.cast_add,he]

lemma share_count (ha : a ∉ W) (hs : H ⊆ star X k a) :
    (∑ Z ∈ star X (k-1) a, ((H.bipartiteBelow (drops W) Z).card : ℝ) * share W Z) =
      ((H.filter fun A => (A ∩ W).Nonempty).card : ℝ) := by
  have e := sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
    (t := star X (k-1) a) (s := H) (drops W) fun _ Z => share W Z
  simp only [sum_const,nsmul_eq_mul] at e
  rw [← e,card_eq_sum_ones, Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro A hA
  rw [sum_drops ha (hs hA)]
  rcases (A ∩ W).eq_empty_or_nonempty with h|h
  · simp [h]
  · have h' : ((A ∩ W).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    simp [h,h']

lemma extensions (hk : 1 ≤ k) (hw : W ⊆ X) (hz : Z ∈ star X (k-1) a) :
    W.card - (k-1) ≤ ((star X k a).bipartiteBelow (drops W) Z).card := by
  obtain ⟨hs,hc,ha⟩ := mem_star.mp hz
  apply le_trans (b := (W \ Z).card)
  · rw [← hc]
    exact le_card_sdiff ..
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

lemma share_bound (hk : 1 ≤ k) (hw : W ⊆ X) (ha : a ∉ W) (ha' : a ∈ X) :
    ((W.card - (k-1) : ℕ) : ℝ) * (∑ Z ∈ star X (k-1) a, share W Z) ≤
      ((X.card-1).choose (k-1) : ℝ) := by
  rw [mul_sum,← card_star ha' hk]
  apply le_trans _ ((share_count ha (Subset.refl (star X k a))).le.trans
    (Nat.cast_le.mpr (card_filter_le ..)))
  refine sum_le_sum fun Z hz => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (extensions hk hw hz)) ?_
  unfold share
  positivity

end Furedi.Local
