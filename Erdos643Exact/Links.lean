module

public import Erdos643Exact.GoodLower

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Maximum degrees of prescribed sets and the links of light extensions. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X A B I T : Finset V} {F H : Finset (Finset V)}
    {x : V} {k i : ℕ}

def maxThrough (H : Finset (Finset V)) (i : ℕ) :=
  ((H.biUnion id).powersetCard i).sup fun I => (through H I).card

lemma through_le (H : Finset (Finset V)) (hi : I.card = i) :
    (through H I).card ≤ maxThrough H i := by
  rcases (through H I).eq_empty_or_nonempty with he|⟨A,ha⟩
  · simp [he]
  obtain ⟨ha,ia⟩ := mem_through.mp ha
  have h : I ⊆ H.biUnion id := fun _ hp => mem_biUnion.mpr ⟨A,ha,ia hp⟩
  exact le_sup (f := fun J => (through H J).card) (mem_powersetCard.mpr ⟨h,hi⟩)

lemma maxThrough_le {d : ℕ} (h : ∀ I, I.card = i → (through H I).card ≤ d) :
    maxThrough H i ≤ d :=
  Finset.sup_le fun I hi => h I (mem_powersetCard.mp hi).2

lemma maxThrough_full (hu : H ⊆ X.powersetCard k) : maxThrough H k ≤ 1 := by
  apply maxThrough_le
  intro I hi
  have e : ∀ A ∈ through H I, I = A := fun A ha =>
    eq_of_subset_of_card_le (mem_through.mp ha).2
      (((mem_powersetCard.mp (hu (mem_through.mp ha).1)).2).trans hi.symm).le
  exact card_le_one.mpr fun A ha B hb => (e A ha).symm.trans (e B hb)

lemma sdiff_inj (ha : I ⊆ A) (hb : I ⊆ B) (e : A \ I = B \ I) : A = B :=
  (union_sdiff_of_subset ha).symm.trans
    ((congrArg (I ∪ ·) e).trans (union_sdiff_of_subset hb))

lemma light_meet (hn : 2*k+1 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hi : I.card = i) (hp : 1 ≤ i) (hik : i < k)
    (ha : A ∈ through (outside F x) I) (hb : B ∈ through (outside F x) I)
    (la : A \ I ∉ heavy X k F x i) (lb : B \ I ∉ heavy X k F x i) :
    ((A \ I) ∩ (B \ I)).Nonempty := by
  obtain ⟨ha,ia⟩ := mem_through.mp ha
  obtain ⟨hb,ib⟩ := mem_through.mp hb
  by_contra h
  have he : A ∩ B = I := by
    apply Subset.antisymm _ (subset_inter ia ib)
    intro p hp
    by_contra hn'
    exact h ⟨p,mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hp).1,hn'⟩,
      mem_sdiff.mpr ⟨(mem_inter.mp hp).2,hn'⟩⟩⟩
  have hne : A ≠ B := by
    intro e
    rw [← e,inter_self] at he
    exact hik.ne (hi.symm.trans (he ▸ (mem_powersetCard.mp (outside_sub hu ha)).2))
  have h₁ : A \ B = A \ I := by
    rw [← he]; ext; simp
  have h₂ : B \ A = B \ I := by
    rw [← he]; ext; simp
  have hh := heavy_diff hn hx hu hf ha hb hne (he ▸ hi : (A ∩ B).card = i) hp
  rw [h₁,h₂] at hh
  exact hh.elim la lb

lemma good_meet (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) {a : V}
    (ha : A ∈ good F x a) (hb : B ∈ good F x a) :
    (A.erase a ∩ B.erase a).Nonempty := by
  have h : ∀ T ∈ good F x a, T ∈ through (outside F x) {a} ∧ T \ {a} ∉ heavy X k F x 1 := by
    intro T ht
    obtain ⟨ht,at',e⟩ := mem_good.mp ht
    refine ⟨mem_through.mpr ⟨ht,singleton_subset_iff.mpr at'⟩,fun he => ?_⟩
    rw [sdiff_singleton_eq_erase] at he
    exact (mem_missing.mp ((heavy_one_iff (by omega : 0 < k)).mp he).2).2 e
  simpa only [sdiff_singleton_eq_erase] using light_meet hn hx hu hf (card_singleton a)
    le_rfl hk (h A ha).1 (h B hb).1 (h A ha).2 (h B hb).2

end Furedi.Local
