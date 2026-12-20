module

public import Erdos643Exact.TraceUnique

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bound degrees in the restricted family by charging one deletion, when available. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

lemma UniqueExt.degree (h : UniqueExt H W) (hu : H ⊆ Y.powersetCard k)
    (hi : I.card = i) (hk : i < k) :
    (through H I).card ≤ (Y \ W).card.choose (k-i) + Y.card.choose (k-i-1) := by
  classical
  let G := through H I
  let P := fun A : Finset V => ((A \ I) ∩ W).Nonempty
  have e := card_filter_add_card_filter_not (s := G) P
  rw [← show (G.filter P).card + (G.filter fun A => ¬ P A).card = (through H I).card from e,
    add_comm]
  apply Nat.add_le_add
  · rw [← card_powersetCard]
    apply card_le_card_of_injOn (· \ I)
    · intro A ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      obtain ⟨ha,ia⟩ := mem_through.mp ha
      obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu ha)
      exact mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr
        ⟨sa (mem_sdiff.mp hz).1,fun zw => hp ⟨z,mem_inter.mpr ⟨hz,zw⟩⟩⟩,
        by rw [card_sdiff_of_subset ia,hi,ca]⟩
    exact fun _ ha _ hb => sdiff_inj (mem_through.mp (mem_filter.mp ha).1).2
      (mem_through.mp (mem_filter.mp hb).1).2
  have de : ∀ A ∈ G.filter P, ∃ a, a ∈ (A \ I) ∩ W := fun _ ha => (mem_filter.mp ha).2
  rcases (G.filter P).eq_empty_or_nonempty with eq|⟨A,hA⟩
  · simp [eq]
  have : Nonempty V := ⟨(de _ hA).choose⟩
  choose! f hf using de
  have hp (A : Finset V) (ha : A ∈ G.filter P) :
      I ⊆ A.erase (f A) ∧ f A ∈ A ∩ W := by
    obtain ⟨g,w⟩ := mem_inter.mp (hf A ha)
    obtain ⟨p,q⟩ := mem_sdiff.mp g
    exact ⟨fun z hz => mem_erase.mpr ⟨by rintro rfl; contradiction,
      (mem_through.mp (mem_filter.mp ha).1).2 hz⟩,mem_inter.mpr ⟨p,w⟩⟩
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun A => A.erase (f A) \ I)
  · intro A ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu (mem_through.mp (mem_filter.mp ha).1).1)
    exact mem_powersetCard.mpr ⟨sdiff_subset.trans ((erase_subset ..).trans sa),
      by rw [card_sdiff_of_subset (hp A ha).1,card_erase_of_mem
        (mem_inter.mp (hp A ha).2).1,ca,hi]; omega⟩
  intro A ha B hb eq
  have e' := sdiff_inj (hp A ha).1 (hp B hb).1 eq
  have g := h (mem_through.mp (mem_filter.mp ha).1).1 (mem_through.mp (mem_filter.mp hb).1).1
    (hp A ha).2 (hp B hb).2 e'
  exact (insert_erase (mem_inter.mp (hp A ha).2).1).symm.trans (by rw [e',g,
    insert_erase (mem_inter.mp (hp B hb).2).1])

end Furedi.Small
