module

public import Erdos643Exact.TwinBad

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Deletion compares edges hitting an arbitrary off-centre set with missing traces. -/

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

lemma deletion_hits (hk : 1 ≤ k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k)
    (ux : x ∉ U) (hi : Upper (X \ U) k) :
    ((missing X k F x).filter (fun A => ¬ Disjoint U A)).card ≤
      ((outside F x).filter (fun A => ¬ Disjoint U A)).card := by
  let Y := X \ U
  let G := inside F Y
  have hg : G ⊆ Y.powersetCard k := fun _ ha => mem_powersetCard.mpr
    ⟨(mem_inside.mp ha).2,(mem_powersetCard.mp (hu (mem_inside.mp ha).1)).2⟩
  have g := hi G hg (hf.mono (filter_subset ..))
  have h := card_balance hk (show x ∈ Y from mem_sdiff.mpr ⟨hx,ux⟩) hg
  have e : outside G x = (outside F x).filter (Disjoint U) := by
    ext A
    simp only [G,Y,mem_outside,mem_inside,mem_filter,subset_sdiff]
    have a : A ∈ F → A ⊆ X := fun ha => (mem_powersetCard.mp (hu ha)).1
    rw [show Disjoint U A ↔ Disjoint A U from disjoint_comm]
    tauto
  have f : missing Y k G x = (missing X k F x).filter (Disjoint U) := by
    ext A
    simp only [G,Y,mem_missing,mem_star,mem_inside,mem_filter,subset_sdiff]
    rw [show Disjoint U A ↔ Disjoint A U from disjoint_comm]
    tauto
  rw [e,f] at h
  change G.card ≤ bound Y.card k at g
  rw [bound] at g
  have d := outside_eq hk hx hu hc
  have l := Nat.div_le_div_right (Nat.sub_le_sub_right (card_le_card (show Y ⊆ X from sdiff_subset)) 1)
    (c := k)
  have l₁ := card_filter_add_card_filter_not (s := missing X k F x) (Disjoint U)
  have l₂ := card_filter_add_card_filter_not (s := outside F x) (Disjoint U)
  omega

end Four
end Furedi.Small
