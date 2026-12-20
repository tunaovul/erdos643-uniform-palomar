module

public import Erdos643Exact.FiveBase

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Use the exact extension count at each exceptional point on X minus x. -/

@[expose] public section

open Finset
namespace Furedi.Local
open Spectral
variable {V : Type*} [DecidableEq V] {X Z W : Finset V} {F H : Finset (Finset V)}
    {x a : V} {k : ℕ}


lemma mixed_at_exact (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ha : a ∈ exceptional X k F x) :
    ((regular X k F x).card + 1) * deg (mixed (outside F x) (regular X k F x)) a
      ≤ (X.card-1).choose (k-1) := by
  let H := (outside F x).filter (a ∈ ·)
  let W := regular X k F x
  have hw : W ⊆ X.erase x := regular_sub
  have haw : a ∉ W := fun h => (mem_sdiff.mp h).2 ha
  have hs : H ⊆ star (X.erase x) k a := by
    intro A hA
    obtain ⟨hA,ha'⟩ := mem_filter.mp hA
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (outside_sub hu hA)
    exact mem_star.mpr ⟨sa,ca,ha'⟩
  have e : deg (mixed (outside F x) W) a =
      (H.filter fun A => (A ∩ W).Nonempty).card := by
    unfold deg mixed H
    rw [filter_filter,filter_filter]
    simp [and_comm]
  have h : (deg (mixed (outside F x) W) a : ℝ) ≤
      ∑ Z ∈ star (X.erase x) (k-1) a, share W Z := by
    rw [e,← share_count haw hs]
    apply sum_le_sum
    intro Z _
    apply mul_le_of_le_one_left (by unfold share; positivity)
    exact_mod_cast drops_unique hk hn hx hu hf (show H ⊆ outside F x from filter_subset ..) Z
  have he := exact_share hk hw haw (exceptional_sub ha)
  rw [card_erase_of_mem hx] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) he

lemma mixed_exact (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    ((regular X k F x).card + 1) *
      (∑ a ∈ exceptional X k F x, deg (mixed (outside F x) (regular X k F x)) a) ≤
      (exceptional X k F x).card * (X.card-1).choose (k-1) := by
  rw [mul_sum]
  exact sum_le_card_nsmul _ _ _ fun a ha => mixed_at_exact hk hn hx hu hf ha

end Furedi.Local

