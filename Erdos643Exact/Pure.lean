module

public import Erdos643Exact.Good

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Edges lying entirely among the exceptional points. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X U : Finset V} {F H : Finset (Finset V)}
    {x : V} {k u : ℕ}

lemma small_choose (hk : 1 ≤ k) (h : u ≤ 2*k) :
    u.choose k ≤ 2 * u.choose (k-1) := by
  have e := Nat.choose_succ_right_eq u (k-1)
  rw [Nat.sub_add_cancel hk] at e
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [e, Nat.mul_comm 2, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma large_choose (hk : 2 ≤ k) (h : 2*k+1 ≤ u) :
    bound u k ≤ 2 * u.choose (k-1) := by
  have e := Nat.add_one_mul_choose_eq (u-1) (k-2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u),show k-2+1=k-1 by omega] at e
  have h₁ : u ≤ u.choose (k-1)*(k-1) :=
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos (show k-2 ≤ u-1 by omega))).trans_eq e
  have h₂ : (u-1)/k ≤ u.choose (k-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le ..).trans (h₁.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le ..))))
  rw [bound,two_mul]
  exact Nat.add_le_add (Nat.choose_le_choose _ (Nat.sub_le ..)) h₂

lemma pure_bound (hk : 2 ≤ k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hs : U ⊆ X.erase x) :
    (inside (outside F x) U).card ≤ 2 * U.card.choose (k-1) := by
  have hh : inside (outside F x) U ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have hU : inside (outside F x) U ⊆ U.powersetCard k := fun A ha =>
    mem_powersetCard.mpr ⟨(mem_inside.mp ha).2,(mem_powersetCard.mp (hu (hh ha))).2⟩
  rcases le_or_gt U.card (2*k) with h|h
  · exact (card_le_card hU).trans (by rw [card_powersetCard]; exact small_choose (by omega) h)
  · have hl := (card_le_card hs).trans_lt (card_erase_lt_of_mem hx)
    exact (hi U (hs.trans (erase_subset ..)) h hl _ hU (hf.mono hh)).trans (large_choose hk h)

lemma incident_bound (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    let U := exceptional X k F x
    let W := regular X k F x
    (k-1) * (missing X k F x).card ≤
      (∑ a ∈ W, (good F x a).card) + (∑ a ∈ U, deg (mixed (outside F x) W) a) +
        2 * U.card.choose (k-1) * k := by
  intro U W
  let H := outside F x
  have hs : U ⊆ X.erase x := exceptional_sub
  have hh : H ⊆ (X.erase x).powersetCard k := outside_sub hu
  have hp : inside H U ⊆ U.powersetCard k := fun A ha =>
    mem_powersetCard.mpr ⟨(mem_inside.mp ha).2,
      (mem_powersetCard.mp (hh (mem_inside.mp ha).1)).2⟩
  have he : H.card * k = (∑ a ∈ W, deg H a) + ∑ a ∈ U, deg H a := by
    rw [← sum_degrees hh]
    exact (sum_sdiff hs).symm
  have he' : (∑ a ∈ U, deg H a) ≤ (∑ a ∈ U, deg (mixed H W) a) + (inside H U).card * k := by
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
  have ht : (k-1) * (missing X k F x).card + (missing X k F x).card ≤ H.card * k := by
    rw [← Nat.succ_mul,show (k-1).succ=k by omega,Nat.mul_comm]
    apply Nat.mul_le_mul_right
    unfold H
    rw [outside_eq (by omega : 0 < k) hx hu hc]
    exact Nat.le_add_right ..
  have hb := Nat.mul_le_mul_right k (pure_bound hk hx hu hf hi hs)
  have hr := regular_bound hk hn hx hu hf
  unfold H W U at *
  omega

end Furedi.Local
