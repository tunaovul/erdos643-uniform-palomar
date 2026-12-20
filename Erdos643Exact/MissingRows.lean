module

public import Erdos643Exact.RectCross

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Turn missing star edges into triples on the complement of x. -/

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

open Rect
def holes (X : Finset V) (F : Finset (Finset V)) (x : V) :=
  tails (missing X 4 F x) {x}

lemma holes_card (X : Finset V) (F : Finset (Finset V)) (x : V) :
    (holes X F x).card = (missing X 4 F x).card := by
  rw [holes,card_tails,through,filter_true_of_mem (fun A ha =>
    singleton_subset_iff.mpr (mem_star.mp (mem_missing.mp ha).1).2.2)]

lemma holes_sub (X : Finset V) (F : Finset (Finset V)) (x : V) :
    holes X F x ⊆ (X.erase x).powersetCard 3 := by
  intro T ht
  obtain ⟨d,h⟩ := mem_tails.mp ht
  obtain ⟨s,c,_⟩ := mem_star.mp (mem_missing.mp h).1
  rw [card_union_of_disjoint d,card_singleton] at c
  exact mem_powersetCard.mpr ⟨subset_erase.mpr
    ⟨subset_union_left.trans s,by simpa using d⟩,by omega⟩

lemma holes_deg (hy : y ≠ x) : degree (holes X F x) y = degree (missing X 4 F x) y := by
  have e : holes X F x = (missing X 4 F x).image (· \ {x}) := by
    rw [holes,tails,through,filter_true_of_mem (fun A ha =>
      singleton_subset_iff.mpr (mem_star.mp (mem_missing.mp ha).1).2.2)]
  have i : Set.InjOn (fun A : Finset V => A \ {x}) ↑(missing X 4 F x) := by
    intro A ha B hb
    exact sdiff_inj (singleton_subset_iff.mpr (mem_star.mp (mem_missing.mp ha).1).2.2)
      (singleton_subset_iff.mpr (mem_star.mp (mem_missing.mp hb).1).2.2)
  unfold degree
  rw [e,filter_image,card_image_of_injOn (i.mono (filter_subset ..))]
  simp [hy]

lemma holes_lost (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F) :
    ((outside F x).card:ℝ)*((X.card-1-4).choose 3:ℝ) ≤
      ((X.card-1).choose 7:ℝ)+lost (outside F x) (holes X F x) := by
  have g := (union_load hx hu).trans (Nat.add_le_add_left (load_le hx hu hf) _)
  unfold lost
  rw [← Nat.cast_sum,← Nat.cast_mul,← Nat.cast_add]
  apply Nat.cast_le (α := ℝ) |>.mpr (by
    apply g.trans
    apply Nat.add_le_add_left
    have e : (∑ A ∈ missing X 4 F x, ((outside F x).filter (Disjoint A)).card) =
        ∑ B ∈ outside F x, ((missing X 4 F x).filter (Disjoint B)).card := by
      simp_rw [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [disjoint_comm]
    rw [e]
    apply sum_le_sum
    intro B _
    apply card_le_card_of_injOn (· \ {x})
    · intro A ha
      obtain ⟨ha,d⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_through.mpr ⟨ha,
        singleton_subset_iff.mpr (mem_star.mp (mem_missing.mp ha).1).2.2⟩),d.mono_right sdiff_subset⟩
    exact fun A ha B hb => sdiff_inj
      (singleton_subset_iff.mpr (mem_star.mp (mem_missing.mp (mem_filter.mp ha).1).1).2.2)
      (singleton_subset_iff.mpr (mem_star.mp (mem_missing.mp (mem_filter.mp hb).1).1).2.2))

end Four
end Furedi.Small
