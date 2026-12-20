module

public import Erdos643Exact.TwinLinks

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Edges containing just one endpoint of the pair. -/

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

lemma twin_good (hn : 10 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hf : Admissible F) (hp : p ∈ X.erase x) (hq : q ∈ X.erase x) (ne : p ≠ q)
    (he : UniqueExt (outside F x) (X.erase x \ {p,q})) :
    (outside (good F x p) q).card ≤ max 7 ((X.card-4)/2) := by
  let W := X.erase x \ {p,q}
  let G := outside (good F x p) q
  have hg : G ⊆ outside F x := fun _ ha => (mem_good.mp (mem_outside.mp ha).1).1
  have cw : W.card = X.card-3 := by
    unfold W
    rw [card_sdiff_of_subset (insert_subset hp (singleton_subset_iff.mpr hq)),card_erase_of_mem hx,
      show ({p,q}:Finset V).card = 2 by simp [ne]]
    omega
  have ht : tails G {p} ⊆ W.powersetCard 3 := by
    intro T ht
    obtain ⟨d,t⟩ := mem_tails.mp ht
    have h₁ := (mem_powersetCard.mp (outside_sub hu (hg t))).1
    have g : p ∉ T := by simpa using d
    have g' : q ∉ T := fun h => (mem_outside.mp t).2 (mem_union_left _ h)
    refine mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_union_left.trans h₁,by simp [g,g']⟩,?_⟩
    rw [tail_size (hg.trans (outside_sub hu)) ht,card_singleton]
  have h' : Meeting (tails G {p}) := by
    intro A ha B hb
    obtain ⟨da,ha⟩ := mem_tails.mp ha
    obtain ⟨db,hb⟩ := mem_tails.mp hb
    have a : p ∉ A := by simpa using da
    have b : p ∉ B := by simpa using db
    simpa [a,b] using good_meet (by decide) (by omega) hx hu hf
      (mem_outside.mp ha).1 (mem_outside.mp hb).1
  have g := linear_sharp (by decide : 2 ≤ 3) ht (tails_sparse he hg ht (by decide)) h'
  rw [card_tails,cw,through,filter_true_of_mem (fun A ha =>
    singleton_subset_iff.mpr (mem_good.mp (mem_outside.mp ha).1).2.1),
    show X.card-3-1=X.card-4 by omega] at g
  exact g

end Four
end Furedi.Small
