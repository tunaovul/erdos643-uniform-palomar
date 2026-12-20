module

public import Erdos643Exact.Links

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The branching inequality (8.4). -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X I : Finset V} {F H L : Finset (Finset V)}
    {x : V} {k i : ℕ}

lemma light_branch (hu : H ⊆ X.powersetCard k) (hi : I.card = i)
    (hs : L ⊆ through H I)
    (hl : ∀ A ∈ L, ∀ B ∈ L, ((A \ I) ∩ (B \ I)).Nonempty) :
    L.card ≤ 1 + (k-i) * (maxThrough H (i+1) - 1) := by
  rcases L.eq_empty_or_nonempty with h|⟨A,ha⟩
  · simp [h]
  obtain ⟨fa,ia⟩ := mem_through.mp (hs ha)
  let extensions := fun b => (through H (insert b I)).erase A
  have hs' : L.erase A ⊆ (A \ I).biUnion extensions := by
    intro B hb
    obtain ⟨ne,hb⟩ := mem_erase.mp hb
    obtain ⟨fb,ib⟩ := mem_through.mp (hs hb)
    obtain ⟨b,hb'⟩ := hl A ha B hb
    obtain ⟨ba,bb⟩ := mem_inter.mp hb'
    exact mem_biUnion.mpr ⟨b,ba,mem_erase.mpr ⟨ne,mem_through.mpr
      ⟨fb,insert_subset (mem_sdiff.mp bb).1 ib⟩⟩⟩
  have hb : (L.erase A).card ≤ (A \ I).card * (maxThrough H (i+1) - 1) := by
    apply (card_le_card hs').trans
    apply card_biUnion_le_card_mul
    intro b h
    obtain ⟨ba,bi⟩ := mem_sdiff.mp h
    unfold extensions
    rw [card_erase_of_mem (mem_through.mpr ⟨fa,insert_subset ba ia⟩)]
    exact Nat.sub_le_sub_right (through_le H (by rw [card_insert_of_notMem bi,hi])) 1
  rw [card_sdiff_of_subset ia,hi,(mem_powersetCard.mp (hu fa)).2,card_erase_of_mem ha] at hb
  omega

lemma maxThrough_step (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hp : 1 ≤ i) (hik : i < k) :
    maxThrough (outside F x) i ≤ (heavy X k F x i).card +
      (1 + (k-i) * (maxThrough (outside F x) (i+1) - 1)) := by
  apply maxThrough_le
  intro I hi
  let T := through (outside F x) I
  let P := fun A => A \ I ∈ heavy X k F x i
  rw [← card_filter_add_card_filter_not (s := T) P]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (· \ I)
    · exact fun _ ha => (mem_filter.mp ha).2
    · exact fun _ ha _ hb e => sdiff_inj (mem_through.mp (mem_filter.mp ha).1).2
        (mem_through.mp (mem_filter.mp hb).1).2 e
  · apply light_branch (outside_sub hu) hi (filter_subset ..)
    intro A ha B hb
    obtain ⟨fa,la⟩ := mem_filter.mp ha
    obtain ⟨fb,lb⟩ := mem_filter.mp hb
    exact light_meet hn hx hu hf hi hp hik fa fb la lb

end Furedi.Local
