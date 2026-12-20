module

public import Erdos643Exact.StarAvoid

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sum the bad incidences by missing trace when every outside
triple extends at most twice. -/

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

variable {G : Finset (Finset V)} {w u : ℕ}

def TwoExt (H : Finset (Finset V)) : Prop :=
  ∀ T : Finset V, T.card = 3 → (through H T).card ≤ 2

lemma double_bad (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (ht : TwoExt (outside F x)) :
    4*(outside F x).card ≤ (∑ a ∈ X.erase x, (good F x a).card) +
      (missing X 4 F x).card*2 := by
  let H := outside F x
  let Y := X.erase x
  let P := holes X F x
  let R := fun (a : V) (T : Finset V) => a ∉ T ∧ insert a T ∈ H
  let bad := fun a => (H.filter (a ∈ ·)).filter fun A => insert x (A.erase a) ∉ F
  have h (a : V) : (bad a).card ≤ (P.bipartiteAbove R a).card := by
    apply card_le_card_of_injOn (·.erase a)
    · intro A ha
      obtain ⟨ha,e⟩ := mem_filter.mp ha
      obtain ⟨ha,aa⟩ := mem_filter.mp ha
      obtain ⟨sa,ca⟩ := mem_powersetCard.mp (outside_sub hu ha)
      have xa := (subset_erase.mp sa).2
      refine mem_filter.mpr ⟨mem_tails.mpr ⟨by simp [xa],?_⟩,
        notMem_erase _ _,by dsimp; rwa [insert_erase aa]⟩
      rw [union_singleton]
      exact mem_missing.mpr ⟨mem_star.mpr ⟨insert_subset hx
        ((erase_subset ..).trans (subset_erase.mp sa).1),
        by rw [card_insert_of_notMem (by simp [xa]),card_erase_of_mem aa,ca],
        mem_insert_self ..⟩,e⟩
    intro A ha B hb eq
    simpa [insert_erase (mem_filter.mp (mem_filter.mp ha).1).2,
      insert_erase (mem_filter.mp (mem_filter.mp hb).1).2] using congrArg (insert a) eq
  have g : (∑ a ∈ Y, (bad a).card) ≤ P.card*2 := by
    apply (sum_le_sum fun a _ => h a).trans
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    refine sum_le_card_nsmul _ _ _ fun T hT => ?_
    apply le_trans _ (ht T (mem_powersetCard.mp (holes_sub X F x hT)).2)
    apply card_le_card_of_injOn (fun a => insert a T)
    · exact fun a ha => mem_through.mpr ⟨(mem_filter.mp ha).2.2,subset_insert ..⟩
    intro a ha b _ eq
    dsimp at eq
    exact (mem_insert.mp (show a ∈ insert b T by rw [← eq]; simp)).resolve_right
      (mem_filter.mp ha).2.1
  rw [show P = holes X F x from rfl,holes_card] at g
  apply le_trans _ (Nat.add_le_add_left g _)
  rw [← sum_add_distrib,mul_comm 4,← sum_degrees (outside_sub hu)]
  exact sum_le_sum fun a _ => (card_filter_add_card_filter_not (s := H.filter (a ∈ ·))
    (fun A => insert x (A.erase a) ∈ F)).symm.le

end Four
end Furedi.Small
