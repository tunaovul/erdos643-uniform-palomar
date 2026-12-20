module

public import Erdos643Exact.PackedBranch

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Good links with no common point, and one group per other point. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {H L : Finset (Finset V)} {I A : Finset V} {a b : V}

lemma link_at (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hab : a ≠ b)
    (ha : A ∈ good F x a) (hb : b ∉ A) :
    deg (good F x a) b ≤ (k-1)*maxThrough (outside F x) 3 := by
  have e : (A.erase a).card = k-1 := by
    obtain ⟨fa,aa,_⟩ := mem_good.mp ha
    rw [card_erase_of_mem aa,(mem_powersetCard.mp (outside_sub hu fa)).2]
  rw [← e]
  apply Columns.meet_bound
  · intro T ht
    obtain ⟨c,hc⟩ := good_meet hk hn hx hu hf ha (mem_filter.mp ht).1
    exact ⟨c,mem_inter.mpr ⟨(mem_inter.mp hc).1,mem_of_mem_erase (mem_inter.mp hc).2⟩⟩
  intro c hc
  have ca := (mem_erase.mp hc).1
  have cb : c ≠ b := fun h => hb (h ▸ mem_of_mem_erase hc)
  apply le_trans _ (through_le (outside F x) (show ({c,a,b}:Finset V).card = 3 by
    simp [ca,cb,hab]))
  apply card_le_card
  intro T ht
  obtain ⟨ht,ct⟩ := mem_filter.mp ht
  obtain ⟨ht,bt⟩ := mem_filter.mp ht
  obtain ⟨ft,at',_⟩ := mem_good.mp ht
  exact mem_through.mpr ⟨ft,by simp [insert_subset_iff,ct,at',bt]⟩

lemma link_group (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hg : (k-1)^2 * maxThrough (outside F x) 3 < (good F x a).card) :
    ∃ b ∈ X.erase x, a ≠ b ∧ (good F x a).card ≤ (through (outside F x) {a,b}).card := by
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hg)
  obtain ⟨fa,aa,_⟩ := mem_good.mp ha
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (outside_sub hu fa)
  by_contra! h
  apply hg.not_ge
  rw [sq,Nat.mul_assoc]
  conv_rhs => lhs; rw [← ca,← card_erase_of_mem aa]
  apply Columns.meet_bound
  · intro T ht
    obtain ⟨c,hc⟩ := good_meet (by omega) hn hx hu hf ha ht
    exact ⟨c,mem_inter.mpr ⟨(mem_inter.mp hc).1,mem_of_mem_erase (mem_inter.mp hc).2⟩⟩
  intro b hb
  have ne := (mem_erase.mp hb).1.symm
  have g := h b (sa (mem_of_mem_erase hb)) ne
  have he : ∃ B ∈ good F x a, b ∉ B := by
    by_contra! ht
    apply g.not_ge
    apply card_le_card
    intro B hB
    obtain ⟨fb,ab,_⟩ := mem_good.mp hB
    exact mem_through.mpr ⟨fb,insert_subset ab (singleton_subset_iff.mpr (ht B hB))⟩
  obtain ⟨B,hB,bB⟩ := he
  exact link_at (by omega) hn hx hu hf ne hB bB

lemma group_pairs {b' : ℕ} (hc : ∀ A ∈ L, A.card = b') {d : ℕ} (hd : ∀ g, deg L g ≤ d) :
    (L.card - b'*d)^2 ≤ apart L := by
  by_cases h : L.card ≤ b'*d
  · simp [Nat.sub_eq_zero_of_le h]
  rw [sq]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.sub_le L.card (b'*d)))
  rw [← smul_eq_mul,← sum_const,apart]
  refine sum_le_sum fun A ha => ?_
  have e : (L.filter fun B => ¬ Disjoint A B).card ≤ b'*d := by
    rw [← hc A ha]
    apply Columns.meet_bound
    · exact fun B hb => not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hb).2
    exact fun g _ => le_trans (card_le_card (filter_subset_filter _ (filter_subset ..))) (hd g)
  have := card_filter_add_card_filter_not (s := L) (Disjoint A)
  omega

def groupExcess (H : Finset (Finset V)) (k : ℕ) (z : V × V) :=
  (through H {z.1,z.2}).card - (k-1)^2 * maxThrough H 3

lemma group_bound (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hab : a ≠ b) :
    groupExcess (outside F x) k (a,b) ^ 2 ≤ apart (red X k F x (a,b)) := by
  have hi : ({a,b} : Finset V).card = 2 := by simp [hab]
  let H := outside F x
  let I : Finset V := {a,b}
  have g : ∀ L ⊆ tails H I, (L.card - (k-2)*maxThrough H 3)^2 ≤ apart L := by
    intro L hl
    apply group_pairs (fun A ha => (tail_size (outside_sub hu) (hl ha)).trans (by rw [hi]))
    intro i
    simpa [deg,through,I,hi] using tail_degree hl {i}
  have h : (tails H I \ heavy X k F x 2).card ≤ (k-2)*maxThrough H 3 := by
    have e := g _ (sdiff_subset (t := heavy X k F x 2))
    have h₀ : apart (tails H I \ heavy X k F x 2) = 0 := by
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
    rw [h₀] at e
    exact Nat.sub_eq_zero_iff_le.mp (eq_zero_of_pow_eq_zero (Nat.eq_zero_of_le_zero e))
  apply le_trans _ (g _ (show red X k F x (a,b) ⊆ _ from inter_subset_left))
  apply Nat.pow_le_pow_left
  have he := card_sdiff_add_card_inter (tails H I) (heavy X k F x 2)
  rw [card_tails] at he
  have h' := Nat.mul_le_mul_right (maxThrough H 3) (show 2*(k-2) ≤ (k-1)^2 by
    nlinarith [show k-1=k-2+1 by omega])
  rw [mul_assoc] at h'
  change (through H I).card - (k-1)^2*maxThrough H 3 ≤ (tails H I ∩ heavy X k F x 2).card - _
  omega

end Furedi.Small
