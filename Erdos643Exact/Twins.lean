module

public import Erdos643Exact.FourStart

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A pair extending the same triple and the missing traces it forces. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

def Twin (H : Finset (Finset V)) (p q : V) : Prop :=
  p ≠ q ∧ ∃ A ∈ H, ∃ B ∈ H, p ∈ A ∧ q ∈ B ∧ A.erase p = B.erase q

lemma unique_of_no_twin (h : ∀ p ∈ W, ∀ q ∈ W, ¬ Twin H p q) : UniqueExt H W := by
  intro A ha B hb p hp q hq e
  by_contra ne
  exact h p (mem_inter.mp hp).2 q (mem_inter.mp hq).2
    ⟨ne,A,ha,B,hb,(mem_inter.mp hp).1,(mem_inter.mp hq).1,e⟩

lemma twin_exists (hu : H ⊆ Y.powersetCard 4) (h : ¬ SmallInter H 2) :
    ∃ p ∈ Y, ∃ q ∈ Y, Twin H p q := by
  unfold SmallInter at h
  push Not at h
  obtain ⟨A,B,ha,hb,ne,e⟩ := h
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu ha)
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp (hu hb)
  obtain ⟨p,pa,pb⟩ := not_subset.mp (show ¬ A ⊆ B from
    fun s => ne (eq_of_subset_of_card_le s (by omega)))
  obtain ⟨q,qb,qa⟩ := not_subset.mp (show ¬ B ⊆ A from
    fun s => ne (eq_of_subset_of_card_le s (by omega)).symm)
  have a : A ∩ B = A.erase p := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨inter_subset_left,by simp [pb]⟩) (by rw [card_erase_of_mem pa]; omega)
  have b : A ∩ B = B.erase q := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨inter_subset_right,by simp [qa]⟩) (by rw [card_erase_of_mem qb]; omega)
  exact ⟨p,sa pa,q,sb qb,by rintro rfl; contradiction,A,ha,B,hb,pa,qb,a.symm.trans b⟩

lemma Twin.pad (h : Twin (outside F x) p q) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F) (U : Finset V)
    (hp : p ∉ U) (hq : q ∉ U) (ux : x ∉ U) :
    (X.card-6-U.card).choose 2 ≤
      (((missing X 4 F x).filter (Disjoint U)).filter fun A => p ∈ A ∨ q ∈ A).card := by
  classical
  obtain ⟨ne,A,ha,B,hb,pa,qb,e⟩ := h
  have xa := (mem_outside.mp ha).2
  have xb := (mem_outside.mp hb).2
  have ca := (mem_powersetCard.mp (outside_sub hu ha)).2
  have pb : p ∉ B := fun b => notMem_erase p A (e.symm ▸ mem_erase.mpr ⟨ne,b⟩)
  have qa : q ∉ A := fun b => notMem_erase q B (e ▸ mem_erase.mpr ⟨ne.symm,b⟩)
  let D := insert x (insert q A)
  have sd : B ⊆ D := by
    rw [← insert_erase qb,← e]
    exact (insert_subset_insert q (erase_subset ..)).trans (subset_insert ..)
  have sa : A ⊆ D := (subset_insert ..).trans (subset_insert ..)
  have cd : D.card ≤ 6 := (card_insert_le ..).trans (by rw [card_insert_of_notMem qa,ca])
  have g := card_union_le D U
  have hn : X.card-6-U.card ≤ (X \ (D ∪ U)).card := by
    rw [card_sdiff]
    have := card_le_card (show (D ∪ U) ∩ X ⊆ D ∪ U from inter_subset_left)
    have := card_le_card (show X ∩ (D ∪ U) ⊆ D ∪ U from inter_subset_right)
    omega
  apply (Nat.choose_le_choose 2 hn).trans
  rw [← card_powersetCard]
  apply card_le_card_of_surjOn (· \ D)
  intro R hr
  obtain ⟨sr,cr⟩ := mem_powersetCard.mp hr
  have rd : Disjoint R D := disjoint_left.mpr fun _ hr =>
    fun hd => (mem_sdiff.mp (sr hr)).2 (mem_union_left _ hd)
  have xd : x ∈ D := mem_insert_self ..
  have f : insert p (insert x R) ∉ F ∨ insert q (insert x R) ∉ F := by
    by_contra! hh
    have z : (A.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem pa,ca]; decide)
    exact hf.common_completions (B := {q}) (W := insert x R) (singleton_nonempty p) z (by simp [ne])
      (by rw [disjoint_union_right]; simp [qa])
      (by rw [disjoint_union_right]; simp [show p ≠ x by rintro rfl; contradiction,
        show q ≠ x by rintro rfl; contradiction,disjoint_right.mp rd (sa pa),disjoint_right.mp rd (sd qb)])
      (by simpa [insert_erase pa] using (mem_outside.mp ha).1)
      (by rw [e]; simpa [insert_erase qb] using (mem_outside.mp hb).1)
      (by rw [singleton_union]; exact hh.1) (by rw [singleton_union]; exact hh.2)
      (by rw [disjoint_insert_right]; exact ⟨by simp [xa],rd.symm.mono_left ((erase_subset ..).trans sa)⟩)
  have aux (y : V) (hy : y ∈ X.erase x) (yd : y ∈ D) (yu : y ∉ U)
      (he : y = p ∨ y = q) (hF : insert y (insert x R) ∉ F) :
      ∃ T ∈ (((missing X 4 F x).filter (Disjoint U)).filter fun A => p ∈ A ∨ q ∈ A), T \ D = R := by
    have yt := mem_erase.mp hy
    refine ⟨insert y (insert x R),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_missing.mpr
      ⟨mem_star.mpr ⟨insert_subset yt.2 (insert_subset hx (sr.trans sdiff_subset)),?_,
        by simp⟩,hF⟩,?_⟩,?_⟩,?_⟩
    · rw [card_insert_of_notMem (by simp [yt.1,disjoint_right.mp rd yd]),
        card_insert_of_notMem (disjoint_right.mp rd xd),cr]
    · rw [disjoint_insert_right,disjoint_insert_right]
      exact ⟨yu,ux,disjoint_right.mpr fun _ hr hu => (mem_sdiff.mp (sr hr)).2 (mem_union_right _ hu)⟩
    · rcases he with rfl|rfl <;> simp
    · ext i
      have : i ∈ R → i ∉ D := fun hi => disjoint_left.mp rd hi
      simp only [mem_sdiff,mem_insert]
      grind
  rcases f with f|f
  · exact aux p ((mem_powersetCard.mp (outside_sub hu ha)).1 pa) (sa pa) hp (Or.inl rfl) f
  exact aux q ((mem_powersetCard.mp (outside_sub hu hb)).1 qb) (sd qb) hq (Or.inr rfl) f

end Four
end Furedi.Small
