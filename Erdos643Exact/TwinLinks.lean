module

public import Erdos643Exact.Twins

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Links on an independent set have small intersections. -/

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

lemma tails_sparse (he : UniqueExt H W) (hs : F ⊆ H)
    (h : tails F I ⊆ W.powersetCard k) (hk : 2 ≤ k) : SmallInter (tails F I) (k-2) := by
  intro A B ha hb ne
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (h ha)
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp (h hb)
  obtain ⟨p,pa,pb⟩ := not_subset.mp (show ¬ A ⊆ B from
    fun s => ne (eq_of_subset_of_card_le s (by omega)))
  obtain ⟨q,qb,qa⟩ := not_subset.mp (show ¬ B ⊆ A from
    fun s => ne (eq_of_subset_of_card_le s (by omega)).symm)
  by_contra! e
  have a : A ∩ B = A.erase p := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨inter_subset_left,by simp [pb]⟩) (by rw [card_erase_of_mem pa]; omega)
  have b : A ∩ B = B.erase q := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨inter_subset_right,by simp [qa]⟩) (by rw [card_erase_of_mem qb]; omega)
  obtain ⟨dA,hA⟩ := mem_tails.mp ha
  obtain ⟨dB,hB⟩ := mem_tails.mp hb
  have g : (A ∪ I).erase p = (B ∪ I).erase q := by
    rw [erase_union_distrib,erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp dA pa),
      erase_eq_of_notMem (disjoint_left.mp dB qb),← a,← b]
  have e' := he (hs hA) (hs hB) (mem_inter.mpr ⟨mem_union_left _ pa,sa pa⟩)
    (mem_inter.mpr ⟨mem_union_left _ qb,sb qb⟩) g
  exact pb (e'.symm ▸ qb)

lemma twin_pair_bound (he : UniqueExt H (Y \ {p,q})) (hu : H ⊆ Y.powersetCard 4)
    (hp : p ∈ Y) (hq : q ∈ Y) (ne : p ≠ q) :
    (through H {p,q}).card*2 ≤ Y.card-2 := by
  let W := Y \ {p,q}
  have h : tails H {p,q} ⊆ W.powersetCard 2 := by
    intro T ht
    obtain ⟨d,t⟩ := mem_tails.mp ht
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr
      ⟨subset_union_left.trans (mem_powersetCard.mp (hu t)).1,d⟩,by rw [tail_size hu ht]; simp [ne]⟩
  have e := tails_sparse he (Subset.refl H) h (by decide)
  have d : (tails H {p,q} : Set (Finset V)).Pairwise Disjoint := by
    intro A ha B hb ne
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (e ha hb ne)))
  rw [← card_tails,← card_matching_union h d]
  have cw : W.card = Y.card-2 := by
    rw [show W = Y \ {p,q} from rfl,card_sdiff_of_subset
      (insert_subset hp (singleton_subset_iff.mpr hq))]
    simp [ne]
  rw [← cw]
  exact card_le_card (biUnion_subset.mpr fun _ hT => (mem_powersetCard.mp (h hT)).1)

end Four
end Furedi.Small
