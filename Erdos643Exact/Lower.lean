module

public import Erdos643Exact.Basic

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The two constructions in §1 of PROOF.md. -/

@[expose] public section

open Finset
namespace Furedi

variable {V : Type*} [DecidableEq V] {X Y A B C D : Finset V}
    {F H : Finset (Finset V)} {k r : ℕ} {x a : V}

/-- Find the blocks successively in the unused set. -/
lemma exists_matching (hk : 0 < k) (hr : r * k ≤ X.card) :
    ∃ H ⊆ X.powersetCard k, H.card = r ∧ (H : Set (Finset V)).Pairwise Disjoint := by
  induction r with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨H, hs, hc, hd⟩ := ih (by omega)
    have hleft : k ≤ (X \ H.biUnion id).card := by
      rw [card_sdiff_of_subset (support_sub hs), card_matching_union hs hd, hc]
      omega
    obtain ⟨A, ha, he⟩ := exists_subset_card_eq hleft
    have hd' : ∀ B ∈ H, Disjoint A B := by
      intro B hb
      exact disjoint_left.mpr fun p hp h => (mem_sdiff.mp (ha hp)).2
        (mem_biUnion.mpr ⟨B, hb, h⟩)
    have hnot : A ∉ H := by
      intro h
      obtain ⟨p, hp⟩ := card_pos.mp (hk.trans_eq he.symm)
      exact disjoint_left.mp (hd' A h) hp hp
    refine ⟨insert A H, insert_subset (mem_powersetCard.mpr
      ⟨ha.trans sdiff_subset, he⟩) hs, by rw [card_insert_of_notMem hnot, hc], ?_⟩
    rw [coe_insert, Set.pairwise_insert_of_symm]
    exact ⟨hd, fun B hb _ => hd' B hb⟩

/-- In a repeated union, a matching edge in one pair rules out a matching edge
in the other pair. The additional hypothesis excludes a pair with no matching edge. -/
private lemma matching_criterion (hu : F ⊆ X.powersetCard k)
    (hd : (H : Set (Finset V)).Pairwise Disjoint)
    (hp : ∀ ⦃A B C D⦄, A ∈ F → B ∈ F → C ∈ F → D ∈ F →
      Disjoint A B → Disjoint C D → A ∪ B = C ∪ D →
      A ≠ C → A ≠ D → B ≠ C → B ≠ D → A ∈ H ∨ B ∈ H) : Admissible F := by
  intro A B C D ha hb hc he hab hce h
  by_contra! hn
  have hbc : B ≠ C := by
    rintro rfl
    exact hn.2 (partner_eq hab.symm hce (by rw [union_comm B, h]))
  have hbe : B ≠ D := by
    rintro rfl
    exact hn.1 (partner_eq hab.symm hce.symm (by rwa [union_comm B, union_comm B C]))
  have hs := hp ha hb hc he hab hce h hn.1 hn.2 hbc hbe
  have ht := hp hc he ha hb hce hab h.symm hn.1.symm hbc.symm hn.2.symm hbe.symm
  have eqc : ∀ ⦃P Q⦄, P ∈ F → Q ∈ F → P.card ≤ Q.card :=
    fun _ _ hP hQ => le_of_eq ((mem_powersetCard.mp (hu hP)).2.trans
      (mem_powersetCard.mp (hu hQ)).2.symm)
  rcases hs with u|u <;> rcases ht with v|v
  · exact hn.2 (cross_eq h (hd u v hn.1) (eqc he ha))
  · rw [union_comm C] at h
    exact hn.1 (cross_eq h (hd u v hn.2) (eqc hc ha))
  · rw [union_comm A] at h
    exact hbe (cross_eq h (hd u v hbc) (eqc he hb))
  · rw [union_comm A, union_comm C] at h
    exact hbc (cross_eq h (hd u v hbe) (eqc hc hb))

def typeOne (X : Finset V) (k : ℕ) (x : V) (H : Finset (Finset V)) :=
  star X k x ∪ H

lemma typeOne_spec (hk : 0 < k) (hx : x ∈ X) (hs : H ⊆ (X.erase x).powersetCard k)
    (hd : (H : Set (Finset V)).Pairwise Disjoint) :
    typeOne X k x H ⊆ X.powersetCard k ∧ Admissible (typeOne X k x H) ∧
    (typeOne X k x H).card = (X.card - 1).choose (k - 1) + H.card := by
  have hu : typeOne X k x H ⊆ X.powersetCard k :=
    union_subset (filter_subset _ _) (hs.trans (powersetCard_mono (erase_subset _ _)))
  refine ⟨hu, matching_criterion hu hd ?_, ?_⟩
  · intro A B C D ha hb _ _ hab _ _ _ _ _ _
    rcases mem_union.mp ha with ha|ha
    · rcases mem_union.mp hb with hb|hb
      · exact False.elim (disjoint_left.mp hab (mem_star.mp ha).2.2 (mem_star.mp hb).2.2)
      · exact Or.inr hb
    · exact Or.inl ha
  · have hdis : Disjoint (star X k x) H := disjoint_left.mpr fun A ha hb =>
      notMem_erase x X ((mem_powersetCard.mp (hs hb)).1 (mem_star.mp ha).2.2)
    rw [typeOne, card_union_of_disjoint hdis, card_star hx hk]

theorem lower (X : Finset V) (hk : 0 < k) (hn : 0 < X.card) :
    ∃ F ⊆ X.powersetCard k, Admissible F ∧ F.card = bound X.card k := by
  obtain ⟨x, hx⟩ := card_pos.mp hn
  obtain ⟨H, hs, hc, hd⟩ := exists_matching (X := X.erase x) hk (Nat.div_mul_le_self _ k)
  obtain ⟨hu, ha, he⟩ := typeOne_spec hk hx hs hd
  exact ⟨_, hu, ha, by rw [he, hc, card_erase_of_mem hx, bound]⟩

/-- Type 2 trades the star edge on the leftover points for a new outside edge. -/
def typeTwo (X : Finset V) (k : ℕ) (x : V) (H : Finset (Finset V))
    (Y : Finset V) (a : V) :=
  insert (insert a Y) ((typeOne X k x H).erase (insert x Y))

lemma typeTwo_spec (hk : 2 ≤ k) (hx : x ∈ X) (hs : H ⊆ (X.erase x).powersetCard k)
    (hd : (H : Set (Finset V)).Pairwise Disjoint)
    (hy : Y ⊆ X.erase x \ H.biUnion id) (hcy : Y.card = k - 1)
    (ha : a ∈ H.biUnion id) :
    typeTwo X k x H Y a ⊆ X.powersetCard k ∧ Admissible (typeTwo X k x H Y a) ∧
    (typeTwo X k x H Y a).card = (X.card - 1).choose (k - 1) + H.card := by
  have hxy : x ∉ Y := fun h => notMem_erase x X (mem_sdiff.mp (hy h)).1
  have hay : a ∉ Y := fun h => (mem_sdiff.mp (hy h)).2 ha
  have hax := mem_erase.mp (support_sub hs ha)
  have hsub : Y ⊆ X := (hy.trans sdiff_subset).trans (erase_subset _ _)
  have hxcard : (insert x Y).card = k := by rw [card_insert_of_notMem hxy]; omega
  have hold : insert x Y ∈ typeOne X k x H :=
    mem_union_left _ (mem_star.mpr ⟨insert_subset hx hsub, hxcard, mem_insert_self ..⟩)
  have hnew : insert a Y ∈ X.powersetCard k := mem_powersetCard.mpr
    ⟨insert_subset hax.2 hsub, by rw [card_insert_of_notMem hay]; omega⟩
  have hneq : x ∉ insert a Y := by simp [hxy, hax.1.symm]
  have hdis : ∀ ⦃P⦄, P ∈ H → Disjoint (insert x Y) P := by
    intro P hp
    refine disjoint_left.mpr fun z hz hzp => ?_
    rcases mem_insert.mp hz with rfl|hz
    · exact notMem_erase _ _ ((mem_powersetCard.mp (hs hp)).1 hzp)
    · exact (mem_sdiff.mp (hy hz)).2 (mem_biUnion.mpr ⟨P, hp, hzp⟩)
  have hn : insert a Y ∉ typeOne X k x H := by
    intro h
    rcases mem_union.mp h with h|h
    · exact hneq (mem_star.mp h).2.2
    · obtain ⟨z, hz⟩ := card_pos.mp (show 0 < Y.card by omega)
      exact disjoint_left.mp (hdis h) (mem_insert_of_mem hz) (mem_insert_of_mem hz)
  obtain ⟨hu, _, he⟩ := typeOne_spec (by omega) hx hs hd
  let F := typeTwo X k x H Y a
  have huf : F ⊆ X.powersetCard k := insert_subset hnew ((erase_subset _ _).trans hu)
  refine ⟨huf, matching_criterion huf hd ?_, ?_⟩
  · have absent : insert x Y ∉ F := by
      intro h
      rcases mem_insert.mp h with h|h
      · exact hn (h ▸ hold)
      · exact notMem_erase _ _ h
    have casesF : ∀ ⦃P⦄, P ∈ F → P = insert a Y ∨ x ∈ P ∨ P ∈ H := by
      intro P hp
      rcases mem_insert.mp hp with h|h
      · exact Or.inl h
      · exact Or.inr ((mem_union.mp (mem_of_mem_erase h)).imp_left fun hs =>
          (mem_star.mp hs).2.2)
    intro A B C D hA hB hC hD hab hcd h nac nad nbc nbd
    by_contra! hno
    have p := (casesF hA).imp_right (fun h => h.resolve_right hno.1)
    have q := (casesF hB).imp_right (fun h => h.resolve_right hno.2)
    have hxAB : x ∈ A ∨ x ∈ B := by
      by_contra! hn'
      have u := p.resolve_right hn'.1
      have v := q.resolve_right hn'.2
      exact disjoint_left.mp hab (u.symm ▸ mem_insert_self a Y) (v.symm ▸ mem_insert_self a Y)
    have hspecial : A = insert a Y ∨ B = insert a Y := by
      rcases p with p|p
      · exact Or.inl p
      · exact Or.inr (q.resolve_right (disjoint_left.mp hab p))
    have sub : insert x Y ⊆ C ∪ D := by
      rw [← h]
      refine insert_subset (mem_union.mpr hxAB) ?_
      rcases hspecial with rfl|rfl
      · exact (subset_insert _ _).trans subset_union_left
      · exact (subset_insert _ _).trans subset_union_right
    have stop : ∀ ⦃P Q⦄, P ∈ H → Q ∈ F → insert x Y ⊆ P ∪ Q → False := by
      intro P Q hp hq hsub'
      have hsq : insert x Y ⊆ Q := fun z hz =>
        (mem_union.mp (hsub' hz)).resolve_left (disjoint_left.mp (hdis hp) hz)
      have eq := eq_of_subset_of_card_le hsq (by rw [hxcard, (mem_powersetCard.mp (huf hq)).2])
      exact absent (eq.symm ▸ hq)
    rcases casesF hC with u|u|u
    · grind
    · rcases casesF hD with v|v|v
      · grind
      · exact disjoint_left.mp hcd u v
      · exact stop v hC (by rwa [union_comm])
    · exact stop u hD sub
  · rw [typeTwo, card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),
        card_erase_add_one hold, he]

theorem lower_typeTwo (X : Finset V) (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ X.card)
    (hdvd : k ∣ X.card) :
    ∃ x ∈ X, ∃ H Y a, typeTwo X k x H Y a ⊆ X.powersetCard k ∧
      Admissible (typeTwo X k x H Y a) ∧ (typeTwo X k x H Y a).card = bound X.card k := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨m, hm⟩ := hdvd
  cases m with
  | zero => rw [Nat.mul_zero] at hm; omega
  | succ r =>
    rw [Nat.mul_succ, Nat.mul_comm k r] at hm
    have he : (X.card - 1) / k = r := by
      apply Nat.div_eq_of_lt_le <;> first | omega | rw [Nat.succ_mul]; omega
    obtain ⟨H, hs, hc, hd⟩ := exists_matching (X := X.erase x) (k := k) (r := r)
      (by omega) (by rw [card_erase_of_mem hx]; omega)
    have hcov : (H.biUnion id).card = r * k := (card_matching_union hs hd).trans (by rw [hc])
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (H.biUnion id).card by omega)
    have hy : (X.erase x \ H.biUnion id).card = k - 1 := by
      rw [card_sdiff_of_subset (support_sub hs), card_erase_of_mem hx, hcov]
      omega
    obtain ⟨hu, ha', hc'⟩ := typeTwo_spec hk hx hs hd (Subset.refl _) hy ha
    exact ⟨x, hx, H, _, a, hu, ha', by rw [hc', hc, bound, he]⟩

end Furedi
