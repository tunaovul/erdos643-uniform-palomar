module

public import Erdos643Exact.FourBase

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Charge triples inside U separately. -/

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

def outerCap (u w : ℕ) :=
  let z := max 7 ((w-1)/2)
  max (max (w/2) 9 + u.choose 2)
    (max (z+u*3) (max (6+u) (z+u) + u.choose 2))

lemma outer_total (hu : G ⊆ Y.powersetCard 3) (he : UniqueExt G (Y \ U)) (hm : Meeting G) :
    G.card ≤ outerCap U.card (Y \ U).card + (inside G U).card := by
  have h := pieces G U hu
  have h₂ : (∑ D ∈ U.powersetCard 2, (part G U D).card) ≤ U.card.choose 2 := by
    have e := sum_le_card_nsmul (U.powersetCard 2) (fun D => (part G U D).card) 1
      fun D hd => two_part hu he (mem_powersetCard.mp hd).2
    rwa [card_powersetCard,smul_eq_mul,mul_one] at e
  apply Nat.sub_le_iff_le_add.mp
  unfold outerCap
  dsimp only
  by_cases g : ∃ i ∈ U, ∀ A ∈ G, i ∈ A
  · obtain ⟨i,hi,gi⟩ := g
    have := one_star hu he hi gi
    apply le_max_of_le_left
    omega
  push Not at g
  obtain ⟨g₁,g₂⟩ := one_sum hu he hm g
  rcases (inside G U).eq_empty_or_nonempty with e|e
  · rw [e,card_empty,add_zero] at h
    have h₀ := (zero_part hu he hm).2
    apply le_max_of_le_right
    by_cases g : ∃ D ∈ U.powersetCard 2, (part G U D).Nonempty
    · obtain ⟨D,hd,T,ht⟩ := g
      apply le_max_of_le_right
      rcases le_or_gt (part G U ∅).card 2 with f|f
      · have hh : (∑ j ∈ U, (part G U {j}).card) ≤ U.card+4 := by
          obtain ⟨sd,cd⟩ := mem_powersetCard.mp hd
          obtain ⟨ht,et⟩ := mem_filter.mp ht
          have cs : (T \ U).card = 1 := by
            rw [card_sdiff,inter_comm,et,(mem_powersetCard.mp (hu ht)).2,cd]
          rw [← sum_sdiff sd]
          have a := sum_le_card_nsmul (U \ D) (fun j => (part G U {j}).card) 1
            fun j hj => ((one_part hu he j).2 T ht (fun ej =>
              (mem_sdiff.mp hj).2 (et ▸ mem_inter.mpr ⟨ej,(mem_sdiff.mp hj).1⟩)) hm).trans_eq cs
          have b := sum_le_card_nsmul D (fun j => (part G U {j}).card) 3 fun j hj => by
            obtain ⟨A,ha,ne⟩ := g j (sd hj)
            exact ((one_part hu he j).2 A ha ne hm).trans
              ((card_le_card sdiff_subset).trans_eq (mem_powersetCard.mp (hu ha)).2)
          rw [smul_eq_mul,mul_one,card_sdiff_of_subset sd,cd] at a
          rw [smul_eq_mul,cd] at b
          have := card_le_card sd
          omega
        omega
      have h₁ : (∑ j ∈ U, (part G U {j}).card) ≤ U.card := by
        have a := sum_le_card_nsmul U (fun j => (part G U {j}).card) 1
          fun j _ => ordinary_limit hu he hm f (mem_powersetCard.mp hd).2 ht j
        rwa [smul_eq_mul,mul_one] at a
      omega
    push Not at g
    have e' : (∑ D ∈ U.powersetCard 2, (part G U D).card) = 0 :=
      sum_eq_zero fun D hd => card_eq_zero.mpr (g D hd)
    apply le_max_of_le_left
    omega
  obtain ⟨a,b⟩ := g₂ e
  apply le_max_of_le_left
  omega

end Four
end Furedi.Small

