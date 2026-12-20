module

public import Erdos643Exact.ColumnLower

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exceptional links of an intersecting family of (k−1)-sets. -/

@[expose] public section

open Finset
namespace Furedi.Columns
variable {V : Type*} [DecidableEq V] {X Z : Finset V} {H : Finset (Finset V)}
    {k : ℕ} {w i : V}

lemma meet_bound {d : ℕ} (hh : ∀ A ∈ H, (Z ∩ A).Nonempty)
    (hd : ∀ i ∈ Z, deg H i ≤ d) : H.card ≤ Z.card*d := by
  have hs : H ⊆ Z.biUnion fun i => H.filter (i ∈ ·) := by
    intro A ha
    obtain ⟨i,hi⟩ := hh A ha
    exact mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,mem_filter.mpr ⟨ha,(mem_inter.mp hi).2⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ hd))

def avoidBoth (H : Finset (Finset V)) (w i : V) :=
  ∃ A ∈ H, w ∉ A ∧ i ∉ A

lemma link_two (hk : 4 ≤ k) (hu : H ⊆ X.powersetCard (k-1))
    (hi : ∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty)
    (hne : w ≠ i) (ha : avoidBoth H w i) :
    deg (H.filter (w ∈ ·)) i ≤ k * (X.card-2).choose (k-4) := by
  obtain ⟨Z,hz,wz,iz⟩ := ha
  have cz := (mem_powersetCard.mp (hu hz)).2
  refine (meet_bound (Z := Z) (fun A h => hi Z hz A (mem_filter.mp (mem_filter.mp h).1).1)
    ?_).trans (Nat.mul_le_mul_right _ (show Z.card ≤ k by omega))
  intro j hj
  let T : Finset V := {j,w,i}
  have ct : T.card = 3 := by
    have e : j ≠ w := by rintro rfl; contradiction
    have f : j ≠ i := by rintro rfl; contradiction
    simp [T,e,f,hne]
  by_cases ht : T ⊆ X
  · apply le_trans (b := (through (X.powersetCard (k-1)) T).card)
    · apply card_le_card
      intro A h
      simp only [mem_filter] at h
      exact mem_through.mpr ⟨hu h.1.1.1, by simp [T,insert_subset_iff,h.2,h.1.2,h.1.1.2]⟩
    rw [through,card_filter_powersetCard_subset _ _ _ ht (by omega),ct,
      show k-1-3=k-4 by omega]
    exact Nat.choose_le_choose _ (by omega)
  · unfold deg
    suffices (((H.filter (w ∈ ·)).filter (i ∈ ·)).filter (j ∈ ·)) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    ·
      intro A h
      simp only [mem_filter] at h
      exact ht (Subset.trans (show T ⊆ A by simp [T,insert_subset_iff,h.2,h.1.2,h.1.1.2])
        (mem_powersetCard.mp (hu h.1.1.1)).1)

lemma few_links (hk : 4 ≤ k) (hu : H ⊆ X.powersetCard (k-1))
    (hi : ∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty) :
    ∃ E : Finset V, E.card ≤ 2*k ∧ ∀ w ∉ E,
      deg H w ≤ k^2 * (X.card-2).choose (k-4) ∨
        ∀ A ∈ H, ∀ B ∈ H, ∃ i, i ≠ w ∧ i ∈ A ∧ i ∈ B := by
  by_cases he : ∃ i, ∀ A ∈ H, i ∈ A
  · obtain ⟨i,hi'⟩ := he
    exact ⟨{i},by simp; omega,fun w hw => Or.inr fun A ha B hb =>
      ⟨i,Ne.symm (by simpa using hw),hi' A ha,hi' B hb⟩⟩
  push Not at he
  by_cases h : ∀ w i, avoidBoth H w i
  · refine ⟨∅,by simp,fun w _ => Or.inl ?_⟩
    obtain ⟨Z,hz,wz⟩ := he w
    have cz := (mem_powersetCard.mp (hu hz)).2
    rw [sq,mul_assoc]
    refine (meet_bound (Z := Z) (fun A ha => hi Z hz A (mem_filter.mp ha).1)
      ?_).trans (Nat.mul_le_mul_right _ (show Z.card ≤ k by omega))
    intro i ii
    exact link_two hk hu hi (by rintro rfl; contradiction) (h w i)
  push Not at h
  obtain ⟨i,j,h⟩ := h
  obtain ⟨A,ha,ia⟩ := he i
  obtain ⟨B,hb,jb⟩ := he j
  have ca := (mem_powersetCard.mp (hu ha)).2
  have cb := (mem_powersetCard.mp (hu hb)).2
  have ij : ∀ T ∈ H, i ∈ T ∨ j ∈ T := by
    intro T ht
    by_contra! hh
    exact h ⟨T,ht,hh⟩
  refine ⟨A ∪ B,(card_union_le ..).trans (by omega),fun w hw => Or.inl ?_⟩
  simp only [mem_union,not_or] at hw
  have h₁ := link_two hk hu hi (show w ≠ i by
    rintro rfl; exact hw.2 ((ij B hb).resolve_right jb)) ⟨A,ha,hw.1,ia⟩
  have h₂ := link_two hk hu hi (show w ≠ j by
    rintro rfl; exact hw.1 ((ij A ha).resolve_left ia)) ⟨B,hb,hw.2,jb⟩
  let G := H.filter (w ∈ ·)
  have hs : G ⊆ G.filter (i ∈ ·) ∪ G.filter (j ∈ ·) := by
    intro T ht
    simp only [mem_union,mem_filter]
    exact (ij T (mem_filter.mp ht).1).imp (fun e => ⟨ht,e⟩) fun e => ⟨ht,e⟩
  refine (card_le_card hs).trans ((card_union_le ..).trans ((Nat.add_le_add h₁ h₂).trans ?_))
  rw [← Nat.add_mul,sq]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end Furedi.Columns
