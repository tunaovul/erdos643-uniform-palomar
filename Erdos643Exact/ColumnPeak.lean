module

public import Erdos643Exact.InnerFour

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Column vertex degrees are triple extension counts. -/

@[expose] public section

noncomputable section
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

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

lemma peak_count (hu : F ⊆ X.powersetCard 4) (ne : y ≠ z) (e : a ∉ ({y,z}:Finset V)) :
    deg (col X 4 F y z) a = (through F (insert a {y,z})).card := by
  have eq : ((col X 4 F y z).filter (a ∈ ·)) = col X 4 (core F a) y z :=
    (core_col (by rintro rfl; simp at e) (by rintro rfl; simp at e)).symm
  rw [deg,eq,count_col (show core F a ⊆ X.powersetCard 4 from (filter_subset ..).trans hu) ne]
  congr 1
  ext
  simp [core,insert_subset_iff,and_assoc]

lemma peak_pos (h : 0 < deg (col X 4 F y z) a) : a ∈ X ∧ a ∉ ({y,z}:Finset V) := by
  obtain ⟨T,ht⟩ := card_pos.mp h
  obtain ⟨ht,at'⟩ := mem_filter.mp ht
  obtain ⟨ht,_,yt,zt,_⟩ := mem_filter.mp ht
  refine ⟨(mem_powersetCard.mp ht).1 at',?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl) <;> contradiction

lemma peak_le (_hn : 3 ≤ X.card) (hu : F ⊆ X.powersetCard 4)
    (hy : y ∈ X) (hz : z ∈ X) (ne : y ≠ z) (a : V) :
    deg (col X 4 F y z) a ≤ X.card-3 := by
  rcases eq_zero_or_pos (deg (col X 4 F y z) a) with g|g
  · omega
  obtain ⟨ax,e⟩ := peak_pos g
  have ht : insert a {y,z} ∈ X.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset ax (insert_subset hy (singleton_subset_iff.mpr hz)),
      by rw [card_insert_of_notMem e]; simp [ne]⟩
  rw [peak_count hu ne e,← ext_card (by decide) hu ht]
  exact (card_le_card (filter_subset ..)).trans_eq (by
    rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2])

lemma off_peak (hn : 3 ≤ X.card) (hu : F ⊆ X.powersetCard 4)
    (hy : y ∈ X) (hz : z ∈ X) (ne : y ≠ z) (x : V) :
    ∃ h : ℕ, h ≤ X.card-3 ∧ (∀ i, i ≠ x → deg (col X 4 F y z) i ≤ h) ∧
      (h = 0 ∨ ∃ i ∈ X.erase x, h = deg (col X 4 F y z) i ∧ i ∉ ({y,z} : Finset V)) := by
  have f : 0 < (X.erase x).card :=
    lt_of_lt_of_le (by omega : 0 < X.card-1) (pred_card_le_card_erase ..)
  obtain ⟨i,hi,g⟩ := (X.erase x).exists_max_image (deg (col X 4 F y z)) (card_pos.mp f)
  refine ⟨_,peak_le hn hu hy hz ne i,?_,?_⟩
  · intro j jx
    rcases eq_zero_or_pos (deg (col X 4 F y z) j) with e|e
    · omega
    exact g _ (mem_erase.mpr ⟨jx,(peak_pos e).1⟩)
  rcases eq_zero_or_pos (deg (col X 4 F y z) i) with e|e
  · exact Or.inl e
  exact Or.inr ⟨i,hi,rfl,(peak_pos e).2⟩

end Four
end Furedi.Small
