module

public import Erdos643Exact.TraceGoodSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Incidences at the non-extension points in mixed edges. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

lemma UniqueExt.mixed_at (hk : 2 ≤ k) (h : UniqueExt F W)
    (hu : F ⊆ Y.powersetCard k) (hw : W ⊆ Y) (ha : a ∈ Y \ W) :
    (W.card+1) * deg (mixed F W) a ≤ Y.card.choose (k-1) := by
  let H := F.filter (a ∈ ·)
  have haw := (mem_sdiff.mp ha).2
  have hs : H ⊆ star Y k a := by
    intro A hA
    obtain ⟨hA,ha'⟩ := mem_filter.mp hA
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu hA)
    exact mem_star.mpr ⟨sa,ca,ha'⟩
  have e : deg (mixed F W) a =
      (H.filter fun A => (A ∩ W).Nonempty).card := by
    unfold deg mixed H
    rw [filter_filter,filter_filter]
    simp [and_comm]
  have h : (deg (mixed F W) a : ℝ) ≤
      ∑ Z ∈ star Y (k-1) a, share W Z := by
    rw [e,← share_count haw hs]
    apply sum_le_sum
    intro Z _
    apply mul_le_of_le_one_left (by unfold share; positivity)
    exact_mod_cast h.drops_one (show H ⊆ F from filter_subset ..) Z
  have he := exact_share hk hw haw (mem_sdiff.mp ha).1
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) he


lemma UniqueExt.mixed_total (hk : 2 ≤ k) (h : UniqueExt H W)
    (hu : H ⊆ Y.powersetCard k) (hw : W ⊆ Y) :
    (W.card+1) * (∑ a ∈ Y \ W, deg (mixed H W) a) ≤ (Y \ W).card * Y.card.choose (k-1) := by
  rw [mul_sum]
  exact sum_le_card_nsmul _ _ _ fun a ha => h.mixed_at hk hu hw ha

end Furedi.Small
