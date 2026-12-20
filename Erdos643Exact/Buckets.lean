module

public import Erdos643Exact.Tails

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bucket estimates for §8 Steps 4–5. The buckets may overlap.
Use all outside edges through the specified pair in each bucket. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X I : Finset V} {F H : Finset (Finset V)}
    {x a b : V} {k : ℕ}

def red (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) (z : V × V) :=
  tails (outside F x) {z.1,z.2} ∩ heavy X k F x 2

def excess (H : Finset (Finset V)) (k : ℕ) (z : V × V) :=
  (through H {z.1,z.2}).card - 2 * threshold H k

lemma light_bound (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hi : I.card = 2) :
    (tails (outside F x) I \ heavy X k F x 2).card ≤ threshold (outside F x) k := by
  let L := tails (outside F x) I \ heavy X k F x 2
  have e : apart L = 0 := by
    apply sum_eq_zero
    intro T ht
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro U hu'
    obtain ⟨hu',hd⟩ := mem_filter.mp hu'
    obtain ⟨ht,lt⟩ := mem_sdiff.mp ht
    obtain ⟨tu,lu⟩ := mem_sdiff.mp hu'
    obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨B,hb,rfl⟩ := mem_image.mp tu
    exact (not_disjoint_iff_nonempty_inter.mpr
      (light_meet hn hx hu hf hi (by omega) hk ha hb lt lu)) hd
  have h := tail_bound (outside_sub hu) hi (show L ⊆ tails (outside F x) I from sdiff_subset)
  rw [e,mul_zero] at h
  exact Nat.sub_eq_zero_iff_le.mp (eq_zero_of_pow_eq_zero (Nat.eq_zero_of_le_zero h))

lemma bucket_bound (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hab : a ≠ b) :
    excess (outside F x) k (a,b) ^ 2 ≤ 2 * apart (red X k F x (a,b)) := by
  have hi : ({a,b} : Finset V).card = 2 := by simp [hab]
  apply le_trans _ (tail_bound (outside_sub hu) hi (show red X k F x (a,b) ⊆ _ from
    inter_subset_left))
  apply Nat.pow_le_pow_left
  have h := light_bound hk hn hx hu hf hi
  have he := card_sdiff_add_card_inter (tails (outside F x) {a,b}) (heavy X k F x 2)
  rw [card_tails] at he
  simp only [excess,red]
  omega

lemma cover_good (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (a : V) :
    ∃ B ⊆ X.erase x, a ∉ B ∧ B.card ≤ k-1 ∧
      (good F x a).card ≤ ∑ b ∈ B, (through (outside F x) {a,b}).card := by
  rcases (good F x a).eq_empty_or_nonempty with e|⟨A,ha⟩
  · exact ⟨∅,empty_subset _,by simp,by simp,by simp [e]⟩
  obtain ⟨fa,aa,_⟩ := mem_good.mp ha
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (outside_sub hu fa)
  refine ⟨A.erase a,(erase_subset ..).trans sa,notMem_erase _ _,
    by rw [card_erase_of_mem aa,ca],?_⟩
  apply le_trans _ (card_biUnion_le (s := A.erase a) (t := fun b => through (outside F x) {a,b}))
  apply card_le_card
  intro T ht
  obtain ⟨b,hb⟩ := good_meet hk hn hx hu hf ha ht
  obtain ⟨ba,bt⟩ := mem_inter.mp hb
  obtain ⟨ft,at',_⟩ := mem_good.mp ht
  exact mem_biUnion.mpr ⟨b,ba,mem_through.mpr ⟨ft,
    insert_subset at' (singleton_subset_iff.mpr (mem_erase.mp bt).2)⟩⟩

end Furedi.Local
