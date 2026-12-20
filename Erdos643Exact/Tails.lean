module

public import Erdos643Exact.TailPairs

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Links at a pair and the two degree bounds in each link. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X I J T : Finset V}
    {H L : Finset (Finset V)} {k : ℕ}

def tails (H : Finset (Finset V)) (I : Finset V) :=
  (through H I).image (· \ I)

lemma mem_tails : T ∈ tails H I ↔ Disjoint T I ∧ T ∪ I ∈ H := by
  constructor
  · intro ht
    obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,ia⟩ := mem_through.mp ha
    exact ⟨sdiff_disjoint,by rwa [union_comm,union_sdiff_of_subset ia]⟩
  · rintro ⟨hd,ht⟩
    exact mem_image.mpr ⟨T ∪ I,mem_through.mpr ⟨ht,subset_union_right⟩,
      union_sdiff_cancel_right hd⟩

@[simp] lemma card_tails (H : Finset (Finset V)) (I : Finset V) :
    (tails H I).card = (through H I).card := by
  apply card_image_of_injOn
  exact fun _ ha _ hb e => sdiff_inj (mem_through.mp ha).2 (mem_through.mp hb).2 e

lemma tail_size (hu : H ⊆ X.powersetCard k) (ht : T ∈ tails H I) :
    T.card = k-I.card := by
  obtain ⟨hd,ht⟩ := mem_tails.mp ht
  have h := (mem_powersetCard.mp (hu ht)).2
  rw [card_union_of_disjoint hd] at h
  omega

lemma tail_degree (hs : L ⊆ tails H I) (J : Finset V) :
    (through L J).card ≤ maxThrough H (I.card + J.card) := by
  rcases (through L J).eq_empty_or_nonempty with h|⟨T,ht⟩
  · simp [h]
  obtain ⟨ht,jt⟩ := mem_through.mp ht
  have hd := ((mem_tails.mp (hs ht)).1.symm).mono_right jt
  apply le_trans _ (through_le H (card_union_of_disjoint hd))
  apply card_le_card_of_injOn (· ∪ I)
  · intro A ha
    obtain ⟨ha,ja⟩ := mem_through.mp ha
    exact mem_through.mpr ⟨(mem_tails.mp (hs ha)).2,
      union_subset subset_union_right (ja.trans subset_union_left)⟩
  · intro A ha B hb e
    have dA := (mem_tails.mp (hs (mem_through.mp ha).1)).1
    have dB := (mem_tails.mp (hs (mem_through.mp hb).1)).1
    exact (union_sdiff_cancel_right dA).symm.trans
      ((congrArg (· \ I) e).trans (union_sdiff_cancel_right dB))

def threshold (H : Finset (Finset V)) (k : ℕ) :=
  maxThrough H 3 + (k-2)*((k-2)*maxThrough H 4)

lemma tail_bound (hu : H ⊆ X.powersetCard k) (hi : I.card = 2) (hs : L ⊆ tails H I) :
    (L.card - threshold H k)^2 ≤ 2 * apart L := by
  refine tail_pairs (fun A ha => (tail_size hu (hs ha)).trans (by rw [hi])) ?_ ?_
  · intro g
    simpa [deg,through,hi] using tail_degree hs {g}
  · intro g h ne
    simpa [hi,ne] using tail_degree hs {g,h}

end Furedi.Local
