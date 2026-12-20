module

public import Erdos643Exact.TraceWeights

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The contribution from mixed edges in Step 2 of §8. -/

@[expose] public section

open Finset
namespace Furedi.Local
open Spectral
variable {V : Type*} [DecidableEq V] {X Z W : Finset V} {F H : Finset (Finset V)}
    {x a : V} {k : ℕ}

lemma drops_unique (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hs : H ⊆ outside F x) (Z : Finset V) :
    (H.bipartiteBelow (drops (regular X k F x)) Z).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨fa,b,hb',rfl⟩ := mem_filter.mp ha
  obtain ⟨hb,c,hc,e⟩ := mem_filter.mp hb
  obtain ⟨ba,bw⟩ := mem_inter.mp hb'
  obtain ⟨cb,cw⟩ := mem_inter.mp hc
  have h := extension_unique hk hn hx hu hf bw cw (notMem_erase b A)
    (by rw [← e]; simp) (by rw [insert_erase ba]; exact hs fa)
    (by rw [← e, insert_erase cb]; exact hs hb)
  rw [← insert_erase ba,← insert_erase cb,e,h]

def mixed (H : Finset (Finset V)) (W : Finset V) :=
  H.filter fun A => (A ∩ W).Nonempty

lemma mixed_at (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ha : a ∈ exceptional X k F x) :
    ((regular X k F x).card - (k-1)) * deg (mixed (outside F x) (regular X k F x)) a
      ≤ (X.card-1).choose (k-1) := by
  let H := (outside F x).filter (a ∈ ·)
  let W := regular X k F x
  have hw : W ⊆ X := regular_sub.trans (erase_subset ..)
  have haw : a ∉ W := fun h => (mem_sdiff.mp h).2 ha
  have hs : H ⊆ star X k a := by
    intro A hA
    obtain ⟨hA,ha'⟩ := mem_filter.mp hA
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu (mem_outside.mp hA).1)
    exact mem_star.mpr ⟨sa,ca,ha'⟩
  have e : deg (mixed (outside F x) W) a =
      (H.filter fun A => (A ∩ W).Nonempty).card := by
    unfold deg mixed H
    rw [filter_filter,filter_filter]
    simp [and_comm]
  have h : (deg (mixed (outside F x) W) a : ℝ) ≤
      ∑ Z ∈ star X (k-1) a, share W Z := by
    rw [e,← share_count haw hs]
    apply sum_le_sum
    intro Z _
    apply mul_le_of_le_one_left (by unfold share; positivity)
    exact_mod_cast drops_unique hk hn hx hu hf (show H ⊆ outside F x from filter_subset ..) Z
  have he := (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg (α := ℝ) (W.card - (k-1)))).trans
    (share_bound (by omega : 1 ≤ k) hw haw (mem_erase.mp (exceptional_sub ha)).2)
  exact_mod_cast he

lemma mixed_bound (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    ((regular X k F x).card - (k-1)) *
      (∑ a ∈ exceptional X k F x, deg (mixed (outside F x) (regular X k F x)) a) ≤
      (exceptional X k F x).card * (X.card-1).choose (k-1) := by
  rw [mul_sum]
  exact sum_le_card_nsmul _ _ _ fun a ha => mixed_at hk hn hx hu hf ha

end Furedi.Local
