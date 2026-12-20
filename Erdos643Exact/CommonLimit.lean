module

public import Erdos643Exact.CommonTails

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The bound on multiplicity for pairs of missing complements. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

def multBound (v k h r : ℕ) :=
  if h+r ≤ k then 1 else max 9 ((v-2*(k-3)-1)/2)

lemma common_limit (ha : A ∈ missing X k F x) (hb : B ∈ missing X k F x)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ne : A ≠ B)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (hr : r ≤ 3 ∨ h+r ≤ k) (hi : (A ∩ B).card ≤ r) :
    (completions (outside F x) A B).card ≤ multBound (X.card-1) k h r := by
  have m := completions_meet ha hb hu hf ne
  have cd : (A \ B).card = k-(A ∩ B).card := by
    rw [card_sdiff,inter_comm B A,(mem_star.mp (mem_missing.mp ha).1).2.1]
  have hh' (T) (ht : T ∈ completions (outside F x) A B)
      (U) (hu' : U ∈ completions (outside F x) A B) (e : T ≠ U) :=
    tails_inter hs (mem_inter.mp ht).1 (mem_inter.mp hu').1 e
  by_cases a : h+(A ∩ B).card ≤ k
  · have he : (completions (outside F x) A B).card ≤ 1 := by
      apply card_le_one.mpr
      intro T ht U hu'
      by_contra e
      have l := hh' T ht U hu' e
      have g := card_pos.mpr (m T ht U hu')
      omega
    apply he.trans
    unfold multBound
    split <;> omega
  have e₃ : (A ∩ B).card = 3 := by omega
  have i₃ : SmallInter (completions (outside F x) A B) 1 := by
    intro T U ht hu' e
    have := hh' T ht U hu' e
    omega
  have g := linear_meet (by decide : 2 ≤ 3) (completions_info ha hu e₃) i₃ m
  have s : (A \ B) ∪ (B \ A) ⊆ X.erase x := by
    obtain ⟨sa,_,xa⟩ := mem_star.mp (mem_missing.mp ha).1
    obtain ⟨sb,_,xb⟩ := mem_star.mp (mem_missing.mp hb).1
    exact subset_erase.mpr ⟨union_subset (sdiff_subset.trans sa) (sdiff_subset.trans sb),
      by simp [xa,xb]⟩
  have d : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ g g' => (mem_sdiff.mp g).2 (mem_sdiff.mp g').1
  have c : (B \ A).card = k-3 := by
    rw [card_sdiff,e₃,(mem_star.mp (mem_missing.mp hb).1).2.1]
  have hx := (mem_star.mp (mem_missing.mp ha).1).1 (mem_star.mp (mem_missing.mp ha).1).2.2
  rw [card_sdiff_of_subset s,card_erase_of_mem hx,card_union_of_disjoint d,c,cd,e₃] at g
  unfold multBound
  split <;> omega

end Furedi.Small
