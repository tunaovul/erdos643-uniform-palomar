module

public import Erdos643Exact.FiveTwo

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A non-star intersecting linear triple family has at most seven members. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma linear_sharp (hi : 2 ≤ i) (hu : H ⊆ X.powersetCard i)
    (hs : SmallInter H 1) (hm : Meeting H) :
    H.card ≤ max (i*(i-1)+1) ((X.card-1)/(i-1)) := by
  rcases H.eq_empty_or_nonempty with e|⟨A,ha⟩
  · simp [e]
  by_cases h : ∃ x ∈ X, ∀ B ∈ H, x ∈ B
  · obtain ⟨x,hx,g⟩ := h
    exact le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr (linear_star hi hu hs hx g))
      (le_max_right ..)
  push Not at h
  apply le_trans _ (le_max_left ..)
  have cover : H.erase A ⊆ A.biUnion (fun x => through (H.erase A) {x}) := by
    intro B hb
    obtain ⟨x,hx⟩ := hm A ha B (mem_of_mem_erase hb)
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,mem_through.mpr
      ⟨hb,singleton_subset_iff.mpr (mem_inter.mp hx).2⟩⟩
  rw [← card_erase_add_one ha]
  apply Nat.add_le_add_right
  apply (card_le_card cover).trans
  rw [← (mem_powersetCard.mp (hu ha)).2]
  apply card_biUnion_le_card_mul
  intro x hx
  have eq : through (H.erase A) {x} = (through H {x}).erase A := by
    ext; simp; tauto
  rw [eq,card_erase_of_mem (mem_through.mpr ⟨ha,singleton_subset_iff.mpr hx⟩)]
  apply Nat.sub_le_sub_right
  obtain ⟨B,hb,xb⟩ := h x ((mem_powersetCard.mp (hu ha)).1 hx)
  have e : through H {x} ⊆ B.biUnion (fun y => through H {x,y}) := by
    intro C hc
    obtain ⟨hc,xc⟩ := mem_through.mp hc
    obtain ⟨y,hy⟩ := hm B hb C hc
    exact mem_biUnion.mpr ⟨y,(mem_inter.mp hy).1,mem_through.mpr
      ⟨hc,insert_subset (singleton_subset_iff.mp xc) (singleton_subset_iff.mpr (mem_inter.mp hy).2)⟩⟩
  apply (card_le_card e).trans
  rw [(mem_powersetCard.mp (hu ha)).2,← (mem_powersetCard.mp (hu hb)).2,← Nat.mul_one B.card]
  exact card_biUnion_le_card_mul _ _ _ fun y hy =>
    hs.unique (by simp [show x ≠ y by rintro rfl; contradiction])

end Furedi.Small

