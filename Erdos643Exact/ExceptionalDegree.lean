module

public import Erdos643Exact.MiddleTable

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Each point of the missing family away from x has at least the same degree
in the outside family. This uses the inductive bound on deleting that point. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local

lemma missing_degree (hk : 2 ≤ k) (hn : k ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k)
    (hx : x ∈ X) {y : V} (hy : y ∈ X.erase x) :
    deg (missing X k F x) y ≤ deg (outside F x) y := by
  obtain ⟨ne,hy'⟩ := mem_erase.mp hy
  have gl := degree_lower hi hu hf hc hy'
  have e := star_filter_card hk hn hx hy'
  rw [ite_eq_right ne,add_zero] at e
  have g : deg (star X k x) y ≤ deg F y := Nat.cast_le (α := ℝ) |>.mp (e.le.trans gl)
  have h : F ∪ missing X k F x = star X k x ∪ outside F x := by
    ext A
    by_cases ha : A ∈ F
    · obtain ⟨hs,ca⟩ := mem_powersetCard.mp (hu ha)
      simp [ha,hs,ca,em]
    · simp [ha]
  have d₁ : Disjoint F (missing X k F x) := disjoint_left.mpr fun _ ha hb =>
    (mem_missing.mp hb).2 ha
  have d₂ : Disjoint (star X k x) (outside F x) := disjoint_left.mpr fun _ ha hb =>
    (mem_outside.mp hb).2 (mem_star.mp ha).2.2
  have add (A B : Finset (Finset V)) (hd : Disjoint A B) :
      deg (A ∪ B) y = deg A y + deg B y := by
    rw [deg,filter_union,card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]
    rfl
  have he := congrArg (fun L => deg L y) h
  rw [add _ _ d₁,add _ _ d₂] at he
  omega

lemma exceptional_sums (hk : 2 ≤ k) (hn : 2*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    let U := exceptional X k F x
    let W := regular X k F x
    let h := U.card * weight (X.card-2*k) (k-1)
    h ≤ 2 * ((k-1) * (missing X k F x).card) ∧
    h ≤ 2 * ((∑ a ∈ U, deg (mixed (outside F x) W) a) + 2 * U.card.choose (k-1) * k) := by
  intro U W h
  let H := outside F x
  have hs : U ⊆ X.erase x := exceptional_sub
  have hh : H ⊆ (X.erase x).powersetCard k := outside_sub hu
  have h₁ : h ≤ 2 * (∑ a ∈ U, deg (missing X k F x) a) := by
    rw [mul_sum]
    apply le_trans (b := ∑ _a ∈ U, weight (X.card-2*k) (k-1)) (by simp [h])
    apply sum_le_sum
    intro a ha
    have hw := (mem_filter.mp (mem_filter.mp ha).2).2
    simpa [through,deg] using hw
  constructor
  · apply h₁.trans
    apply Nat.mul_le_mul_left
    rw [hits,mul_comm]
    apply sum_le_card_nsmul
    intro A ha
    obtain ⟨_,ca,xa⟩ := mem_star.mp (mem_missing.mp ha).1
    have se : U ∩ A ⊆ A.erase x := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp (hs (mem_inter.mp hy).1)).1,(mem_inter.mp hy).2⟩
    exact (card_le_card se).trans (by rw [card_erase_of_mem xa,ca])
  apply h₁.trans
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum fun _ ha => missing_degree hk (by omega) (erasure_upper hn hi)
    hu hf hc hx (hs ha))
  have hp : inside H U ⊆ U.powersetCard k := fun A ha =>
    mem_powersetCard.mpr ⟨(mem_inside.mp ha).2,
      (mem_powersetCard.mp (hh (mem_inside.mp ha).1)).2⟩
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right k (pure_bound hk hx hu hf hi hs)) _)
  rw [← sum_degrees hp,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro A hA
  obtain ⟨hA,aa⟩ := mem_filter.mp hA
  by_cases h : A ⊆ U
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_inside.mpr ⟨hA,h⟩,aa⟩)
  obtain ⟨b,ba,bu⟩ := not_subset.mp h
  have bw : b ∈ W := mem_sdiff.mpr ⟨(mem_powersetCard.mp (hh hA)).1 ba,bu⟩
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hA,b,mem_inter.mpr ⟨ba,bw⟩⟩,aa⟩)

end Furedi.Small
