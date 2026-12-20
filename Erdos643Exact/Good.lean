module

public import Erdos643Exact.Mixed

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting good incidences at regular points. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X A : Finset V} {F : Finset (Finset V)}
    {x a : V} {k : ℕ}

def good (F : Finset (Finset V)) (x a : V) :=
  ((outside F x).filter (a ∈ ·)).filter fun A => insert x (A.erase a) ∈ F

@[simp] lemma mem_good : A ∈ good F x a ↔
    A ∈ outside F x ∧ a ∈ A ∧ insert x (A.erase a) ∈ F := by
  simp only [good,mem_filter,and_assoc]

lemma regular_bound (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    (∑ a ∈ regular X k F x, deg (outside F x) a) ≤
      (∑ a ∈ regular X k F x, (good F x a).card) + (missing X k F x).card := by
  let bad := fun a => ((outside F x).filter (a ∈ ·)).filter
    fun A => insert x (A.erase a) ∉ F
  let tr := fun (a : V) (A : Finset V) => insert x (A.erase a)
  let R := fun a => (bad a).image (tr a)
  let W := regular X k F x
  have eq : ∀ a A b B, A ∈ bad a → B ∈ bad b → tr a A = tr b B →
      A.erase a = B.erase b := by
    intro a A b B hA hB e
    have xa := (mem_outside.mp (mem_filter.mp (mem_filter.mp hA).1).1).2
    have xb := (mem_outside.mp (mem_filter.mp (mem_filter.mp hB).1).1).2
    simpa [tr,xa,xb] using congrArg (fun T => T.erase x) e
  have cr : ∀ a, (R a).card = (bad a).card := by
    intro a
    apply card_image_of_injOn
    intro A hA B hB e
    have ha := (mem_filter.mp (mem_filter.mp hA).1).2
    have hb := (mem_filter.mp (mem_filter.mp hB).1).2
    exact (insert_erase ha).symm.trans
      ((congrArg (insert a) (eq a A a B hA hB e)).trans (insert_erase hb))
  have hd : (W : Set V).PairwiseDisjoint R := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
    obtain ⟨B,hB,e⟩ := mem_image.mp ht'
    have ee := eq b B a A hB hA e
    obtain ⟨fa,aa⟩ := mem_filter.mp (mem_filter.mp hA).1
    obtain ⟨fb,bb⟩ := mem_filter.mp (mem_filter.mp hB).1
    exact hab (extension_unique hk hn hx hu hf ha hb (notMem_erase a A)
      (by rw [← ee]; simp) (by rwa [insert_erase aa]) (by rwa [← ee,insert_erase bb]))
  have hs : W.biUnion R ⊆ missing X k F x := by
    intro T ht
    obtain ⟨a,_,ht⟩ := mem_biUnion.mp ht
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ht
    obtain ⟨hA,h⟩ := mem_filter.mp hA
    obtain ⟨fa,aa⟩ := mem_filter.mp hA
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu (mem_outside.mp fa).1)
    have xa := (mem_outside.mp fa).2
    refine mem_missing.mpr ⟨mem_star.mpr ⟨insert_subset hx ((erase_subset ..).trans sa),
      ?_,mem_insert_self ..⟩,h⟩
    rw [card_insert_of_notMem (by simp [xa]),card_erase_of_mem aa,ca]; omega
  apply le_trans _ (Nat.add_le_add_left (card_le_card hs) _)
  rw [card_biUnion hd,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [cr]
  exact (card_filter_add_card_filter_not (s := (outside F x).filter (a ∈ ·))
    (fun A => insert x (A.erase a) ∈ F)).symm.le

end Furedi.Local
