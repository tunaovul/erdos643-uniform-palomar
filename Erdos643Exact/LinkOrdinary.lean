module

public import Erdos643Exact.LinkDisjoint

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! If the ordinary part has at least three triples and a member uses
two exceptional points, all ordinary triples share its remaining point. -/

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

lemma zero_part (hu : G ⊆ Y.powersetCard 3) (he : UniqueExt G (Y \ U)) (hm : Meeting G) :
    let K := part G U ∅
    SmallInter K 1 ∧ K.card ≤ max 7 (((Y \ U).card-1)/2) := by
  intro K
  have s : K ⊆ (Y \ U).powersetCard 3 := by
    intro A ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu ha)
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨sa,disjoint_iff_inter_eq_empty.mpr e⟩,ca⟩
  have e : tails K ∅ = K := by ext; simp [mem_tails]
  have g := tails_sparse he (show K ⊆ G from filter_subset ..) (I := ∅) (k := 3)
    (by rwa [e]) (by decide)
  rw [e] at g
  exact ⟨g,linear_sharp (by decide : 2 ≤ 3) s g
    (fun _ ha _ hb => hm _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1)⟩

lemma ordinary_limit (hu : G ⊆ Y.powersetCard 3) (he : UniqueExt G (Y \ U)) (hm : Meeting G)
    (h : 3 ≤ (part G U ∅).card) (hd : D.card = 2) (ht : T ∈ part G U D)
    (i : V) : (part G U {i}).card ≤ 1 := by
  obtain ⟨ht,e⟩ := mem_filter.mp ht
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (T \ U).card = 1 by
    rw [card_sdiff,inter_comm U T,e,hd,(mem_powersetCard.mp (hu ht)).2])
  have pp : p ∈ T \ U := by rw [hp]; simp
  have pn := (mem_sdiff.mp pp).2
  let K := part G U ∅
  have h₀ (A : Finset V) (ha : A ∈ K) : p ∈ A := by
    obtain ⟨ha,g⟩ := mem_filter.mp ha
    obtain ⟨y,hy⟩ := hm A ha T ht
    obtain ⟨ya,yt⟩ := mem_inter.mp hy
    have y' : y ∈ T \ U := mem_sdiff.mpr ⟨yt,disjoint_left.mp
      (disjoint_iff_inter_eq_empty.mpr g) ya⟩
    exact (mem_singleton.mp (hp ▸ y')) ▸ ya
  have h₁ (j : V) (ne : j ≠ p) : deg K j ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨ha,ja⟩ := mem_filter.mp ha
    obtain ⟨hb,jb⟩ := mem_filter.mp hb
    by_contra hn
    have a : ({j,p}:Finset V) ⊆ A ∩ B := insert_subset (mem_inter.mpr ⟨ja,jb⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨h₀ A ha,h₀ B hb⟩))
    simpa [ne] using (card_le_card a).trans ((zero_part hu he hm).1 ha hb hn)
  have h₂ (A : Finset V) (ha : A ∈ part G U {i}) : p ∈ A := by
    by_contra g
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have c : (A \ U).card = 2 := by
      rw [card_sdiff,inter_comm U A,e,(mem_powersetCard.mp (hu ha)).2,card_singleton]
    have l : K.card ≤ (A \ U).card*1 := by
      apply meet_bound
      · intro B hb
        obtain ⟨hb,f⟩ := mem_filter.mp hb
        obtain ⟨y,hy⟩ := hm A ha B hb
        obtain ⟨ya,yb⟩ := mem_inter.mp hy
        exact ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ya,disjoint_left.mp
          (disjoint_iff_inter_eq_empty.mpr f) yb⟩,yb⟩⟩
      intro y hy
      exact h₁ _ (fun yp => g (yp ▸ (mem_sdiff.mp hy).1))
    rw [c] at l
    exact (show ¬ 3 ≤ 2*1 by decide) (h.trans l)
  let L := tails (part G U {i}) {i}
  have hl : L ⊆ (Y \ U).powersetCard 2 := by simpa only [card_singleton] using part_tail hu {i} U
  have hg := tails_sparse he (filter_subset ..) hl (by decide)
  have h₃ (A : Finset V) (ha : A ∈ L) : p ∈ A := by
    have ha' := (mem_tails.mp ha).2
    apply (mem_union.mp (h₂ _ ha')).resolve_right
    intro g
    exact pn (mem_inter.mp (show p ∈ (A ∪ {i}) ∩ U by rw [(mem_filter.mp ha').2]; exact g)).2
  rw [← part_card]
  apply card_le_one.mpr
  intro A ha B hb
  by_contra ne
  exact (card_pos.mpr ⟨p,mem_inter.mpr ⟨h₃ _ ha,h₃ _ hb⟩⟩).not_ge (hg ha hb ne)

end Four
end Furedi.Small
