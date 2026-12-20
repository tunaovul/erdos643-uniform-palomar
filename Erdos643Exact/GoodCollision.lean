module

public import Erdos643Exact.ShortCharge

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Good incidences on all vertices when outside extensions are unique. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma distinct_good (hk : 2 ≤ k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hs' : SmallInter (outside F x) (k-2)) :
    (∑ a ∈ X.erase x, deg (outside F x) a) ≤
      (∑ a ∈ X.erase x, (good F x a).card) + (missing X k F x).card := by
  let bad := fun a => ((outside F x).filter (a ∈ ·)).filter
    fun A => insert x (A.erase a) ∉ F
  let tr := fun (a : V) (A : Finset V) => insert x (A.erase a)
  let R := fun a => (bad a).image (tr a)
  let W := X.erase x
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
    have ne : A ≠ B := by
      rintro rfl
      exact hab (by
        by_contra h
        have g : a ∈ A.erase b := mem_erase.mpr ⟨h,aa⟩
        rw [ee] at g
        exact notMem_erase _ _ g)
    have g : A.erase a ⊆ A ∩ B := subset_inter (erase_subset ..)
      (by rw [← ee]; exact erase_subset ..)
    have gg := (card_le_card g).trans (hs' fa fb ne)
    rw [card_erase_of_mem aa,(mem_powersetCard.mp (outside_sub hu fa)).2] at gg
    omega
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


def hits2 (i : ℕ) := if 2 ≤ i then i else 0

def collisions (H : Finset (Finset V)) :=
  Furedi.offDiag H (fun A B => hits2 (A ∩ B).card)

lemma good_collision (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    let g := ∑ a ∈ X.erase x, (good F x a).card
    g^2 ≤ (X.card-1)*(collisions (outside F x)+g) := by
  let H := outside F x
  let W := X.erase x
  intro g
  have e (a) : H.filter (fun A => A ∈ good F x a) = good F x a :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr fun _ h => (mem_good.mp h).1)
  have h := pair_count H W (fun A a => A ∈ good F x a)
  simp only [bipartiteBelow,e] at h
  have gg : (∑ a ∈ W, (good F x a).card * ((good F x a).card-1)) ≤ collisions H := by
    rw [← h]
    refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
    let U := W.filter (fun a => A ∈ good F x a ∧ B ∈ good F x a)
    change U.card ≤ hits2 (A ∩ B).card
    rcases U.eq_empty_or_nonempty with hu'|⟨a,ha⟩
    · simp [hu']
    obtain ⟨_,ga,gb⟩ := mem_filter.mp ha
    obtain ⟨b,hb⟩ := good_meet hk hn hx hu hf ga gb
    have h₀ : ({a,b} : Finset V) ⊆ A ∩ B := insert_subset
      (mem_inter.mpr ⟨(mem_good.mp ga).2.1,(mem_good.mp gb).2.1⟩)
      (singleton_subset_iff.mpr (inter_subset_inter (erase_subset ..) (erase_subset ..) hb))
    have e' : a ≠ b := Ne.symm (mem_erase.mp (mem_inter.mp hb).1).1
    rw [hits2,ite_eq_left (show 2 ≤ (A ∩ B).card by simpa [e'] using card_le_card h₀)]
    exact card_le_card fun y hy => mem_inter.mpr
      ⟨(mem_good.mp (mem_filter.mp hy).2.1).2.1,(mem_good.mp (mem_filter.mp hy).2.2).2.1⟩
  apply le_trans (sq_sum_le_card_mul_sum_sq (s := X.erase x) (f := fun a => (good F x a).card))
  rw [card_erase_of_mem hx]
  apply Nat.mul_le_mul_left
  have p (i : ℕ) : i^2 = i*(i-1)+i := by cases i with
    | zero => decide
    | succ i => rw [Nat.succ_sub_one]; ring
  simp_rw [p,sum_add_distrib]
  exact Nat.add_le_add_right gg _

end Furedi.Small
