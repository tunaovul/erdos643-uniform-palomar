module

public import Erdos643Exact.BranchSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The counting inequality of §8 Step 5. For a fixed T₀, count partners B
of A according to a single point of A ∩ T₀. No global assignment is needed. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {T A B : Finset V} {H : Finset (Finset V)}
    {b d f : ℕ}

def apart (H : Finset (Finset V)) := ∑ A ∈ H, (H.filter (Disjoint A)).card

abbrev crosses (T A B : Finset V) :=
  ∃ g ∈ T, ∃ h ∈ B, g ≠ h ∧ ({g,h} : Finset V) ⊆ A

lemma cross_bound (ht : T.card = b) (hb : B.card = b)
    (h₂ : ∀ g h : V, g ≠ h → (through H {g,h}).card ≤ f) :
    (H.bipartiteBelow (crosses T) B).card ≤ b * (b*f) := by
  let R := fun g => (B.erase g).biUnion fun h => through H {g,h}
  have hs : H.bipartiteBelow (crosses T) B ⊆ T.biUnion R := by
    intro A ha
    obtain ⟨ha,g,hg,h,hh,ne,e⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨g,hg,mem_biUnion.mpr ⟨h,mem_erase.mpr ⟨ne.symm,hh⟩,
      mem_through.mpr ⟨ha,e⟩⟩⟩
  apply (card_le_card hs).trans
  rw [← ht]
  refine card_biUnion_le_card_mul _ _ _ fun g _ => ?_
  apply le_trans _ (Nat.mul_le_mul_right f ((card_le_card (erase_subset g B)).trans_eq
    (hb.trans ht.symm)))
  exact card_biUnion_le_card_mul _ _ _ fun h hh => h₂ g h (mem_erase.mp hh).1.symm

lemma one_partner (H : Finset (Finset V)) (T A : Finset V)
    (h₁ : ∀ g, deg H g ≤ d) :
    H.card ≤ (if Disjoint T A then H.card else 0) + d +
      (H.filter (Disjoint A)).card + (H.bipartiteAbove (crosses T) A).card := by
  by_cases hd : Disjoint T A
  · rw [ite_eq_left hd]; omega
  rw [ite_eq_right hd,zero_add]
  obtain ⟨g,hg,ga⟩ := not_disjoint_iff.mp hd
  have hs : H ⊆ ((H.filter (g ∈ ·)) ∪ H.filter (Disjoint A)) ∪
      H.bipartiteAbove (crosses T) A := by
    intro B hb
    by_cases gb : g ∈ B
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,gb⟩))
    by_cases h : Disjoint A B
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
    obtain ⟨p,pa,pb⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_filter.mpr ⟨hb,g,hg,p,pb,fun e => gb (e ▸ pb),
      insert_subset ga (singleton_subset_iff.mpr pa)⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right (h₁ g) _)) _))

lemma partner_count (hc : ∀ A ∈ H, A.card = b) (h₁ : ∀ g, deg H g ≤ d)
    (h₂ : ∀ g h : V, g ≠ h → (through H {g,h}).card ≤ f) :
    H.card * H.card ≤ H.card * (d + b*(b*f)) + 2 * apart H := by
  rcases H.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨T,ht,hm⟩ := H.exists_min_image (fun A => (H.filter (Disjoint A)).card) he
  have hd : (H.filter (Disjoint T)).card * H.card ≤ apart H := by
    simpa [apart,Nat.mul_comm] using sum_le_sum hm
  have h := sum_le_sum (s := H) (fun A _ => one_partner H T A h₁)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,sum_const,smul_eq_mul,
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at h
  have h' : (∑ B ∈ H, (H.bipartiteBelow (crosses T) B).card) ≤ H.card * (b*(b*f)) :=
    sum_le_card_nsmul _ _ _ fun B hb => cross_bound (hc T ht) (hc B hb) h₂
  change (H.filter (fun A => Disjoint T A)).card * H.card ≤ apart H at hd
  unfold apart at *
  rw [Nat.mul_add]
  omega

lemma tail_pairs (hc : ∀ A ∈ H, A.card = b) (h₁ : ∀ g, deg H g ≤ d)
    (h₂ : ∀ g h : V, g ≠ h → (through H {g,h}).card ≤ f) :
    (H.card - (d + b*(b*f)))^2 ≤ 2 * apart H := by
  have h := partner_count hc h₁ h₂
  generalize H.card = j, d + b*(b*f) = s, apart H = e at *
  rcases le_or_gt j s with h'|h'
  · simp [Nat.sub_eq_zero_of_le h']
  have he : j * (j-s) + j*s = j*j := by rw [← Nat.mul_add,Nat.sub_add_cancel h'.le]
  rw [pow_two]
  exact (Nat.mul_le_mul_right _ (Nat.sub_le j s)).trans (by omega)

end Furedi.Local
