module

public import Erdos643Exact.DeleteSet

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The cost of having a pair of competing extensions, in terms of missing edges. -/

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

lemma twin_count (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hp : p ∈ X.erase x) (hq : q ∈ X.erase x) (h : Twin (outside F x) p q) :
    let m := (missing X 4 F x).card
    let w := (X.card-6).choose 2
    w+(X.card-8).choose 2 ≤ m ∨
      3*w ≤ 2*max 7 ((X.card-4)/2)+(X.card-3)/2+2*m := by
  intro m w
  let U := ({p,q}:Finset V)
  let H := outside F x
  let M := missing X 4 F x
  let l := (M.filter (Disjoint U)).card
  have ne := h.1
  have cu : U.card = 2 := by simp [U,ne]
  have ux : x ∉ U := by simp [U,(mem_erase.mp hp).1.symm,(mem_erase.mp hq).1.symm]
  have s : U ⊆ X := insert_subset (mem_erase.mp hp).2 (singleton_subset_iff.mpr (mem_erase.mp hq).2)
  have e : w ≤ (M.filter (fun A => ¬ Disjoint U A)).card := by
    simpa [U,M,w,or_iff_not_imp_left] using h.pad hx hu hf ∅ (by simp) (by simp) (by simp)
  have l₁ : w+l ≤ m := by
    have := card_filter_add_card_filter_not (s := M) (Disjoint U)
    change _ ≤ M.card
    unfold l
    omega
  by_cases he : UniqueExt H (X.erase x \ U)
  · right
    have h₁ := twin_side hx hu (mem_erase.mp hp).1 (mem_erase.mp hq).1
    have h₂ := twin_side hx hu (mem_erase.mp hq).1 (mem_erase.mp hp).1
    rw [show ({q,p}:Finset V) = U by ext; simp [U,or_comm]] at h₂
    have g₁ := twin_good (by omega) hx hu hf hp hq ne he
    have g₂ := twin_good (by omega) hx hu hf hq hp ne.symm (by rwa [show ({q,p}:Finset V) = U by ext; simp [U,or_comm]])
    have g₃ := twin_pair_bound he (outside_sub hu) hp hq ne
    rw [card_erase_of_mem hx] at g₃
    have h₃ := e.trans (deletion_hits (by decide) hx hu hf hc ux (hi _ sdiff_subset
      (by rw [card_sdiff_of_subset s,cu]; omega) (by rw [card_sdiff_of_subset s,cu]; omega)))
    have g : H.filter (fun A => ¬ Disjoint U A) ⊆
        ((outside H q).filter (p ∈ ·) ∪ (outside H p).filter (q ∈ ·)) ∪ through H {p,q} := by
      intro A ha
      simp only [mem_union,mem_filter,mem_outside,mem_through,insert_subset_iff,singleton_subset_iff]
      simp [U] at ha
      tauto
    have g' := h₃.trans ((card_le_card g).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _)))
    unfold l M H U at *
    omega
  left
  have h' : ∃ a ∈ X.erase x \ U, ∃ b ∈ X.erase x \ U, Twin H a b := by
    by_contra! hh
    exact he (unique_of_no_twin hh)
  obtain ⟨a,ha,b,hb,ab⟩ := h'
  have g := ab.pad hx hu hf U (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 ux
  rw [cu,show X.card-6-2=X.card-8 by omega] at g
  exact (Nat.add_le_add_left (g.trans (card_le_card (filter_subset ..))) w).trans l₁

end Four
end Furedi.Small
