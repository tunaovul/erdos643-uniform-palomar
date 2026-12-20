module

public import Erdos643Exact.PeakHits

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Missing triples forced by the largest off-centre degree. -/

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

lemma core_left (hu : F ⊆ X.powersetCard 4) (hx : x ∈ X) (ne : x ∉ B)
    (hb : B ∈ X.powersetCard 2) :
    deg F x + ((missing X 4 F x).filter (Disjoint B)).card =
      hitCount (core F x) B + (X.card-3).choose 3 := by
  let M := (missing X 4 F x).filter (Disjoint B)
  let G := inside (core F x) (X \ B)
  have e : G ∪ M = star (X \ B) 4 x := by
    ext A
    simp only [G,M,mem_union,mem_inside,core,mem_filter,mem_missing,mem_star,subset_sdiff]
    have a : A ∈ F → A ⊆ X ∧ A.card = 4 := fun h => mem_powersetCard.mp (hu h)
    rw [show Disjoint B A ↔ Disjoint A B from disjoint_comm]
    tauto
  have d : Disjoint G M := by
    apply disjoint_left.mpr
    intro A ha hm
    exact (mem_missing.mp (mem_filter.mp hm).1).2 (mem_filter.mp (mem_inside.mp ha).1).1
  have c := card_union_of_disjoint d
  rw [e,card_star (mem_sdiff.mpr ⟨hx,ne⟩) (by decide),
    card_sdiff_of_subset (mem_powersetCard.mp hb).1,(mem_powersetCard.mp hb).2] at c
  have f := hit_inside ((show core F x ⊆ F from filter_subset ..).trans hu) B
  change hitCount (core F x) B + G.card = deg F x at f
  change (X.card-3).choose 3 = G.card + M.card at c
  rw [← f,c,add_assoc]

lemma outside_ext (hu : F ⊆ X.powersetCard 4)
    (ht : T ∈ (X.erase x).powersetCard 3) :
    (through F T).card-1 ≤ (extSet (X.erase x) (outside F x) T).card := by
  have sx := (mem_powersetCard.mp ht).1
  have xt := (subset_erase.mp sx).2
  have ht' : T ∈ X.powersetCard 3 :=
    mem_powersetCard.mpr ⟨sx.trans (erase_subset ..),(mem_powersetCard.mp ht).2⟩
  rw [← ext_card (by decide) hu ht']
  apply (pred_card_le_card_erase (s := extSet X F T) (a := x)).trans
  apply card_le_card
  intro y hy
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  obtain ⟨hy,fy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,(mem_sdiff.mp hy).1⟩,
    (mem_sdiff.mp hy).2⟩,mem_outside.mpr ⟨fy,by simp [xt,ne.symm]⟩⟩

lemma peak_forced (hu : F ⊆ X.powersetCard 4) (hf : Admissible F) (hx : x ∈ X)
    (hb : B ∈ (X.erase x).powersetCard 2)
    (h : w = 0 ∨ ∃ i ∈ X.erase x, w = (through F (insert i B)).card ∧ i ∉ B) :
    deg F x + forced (X.card-1) (w-1) ≤ hitCount (core F x) B + (X.card-3).choose 3 := by
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  rw [← core_left hu hx (subset_erase.mp sb).2
    (mem_powersetCard.mpr ⟨sb.trans (erase_subset ..),cb⟩)]
  apply Nat.add_le_add_left
  rcases h with rfl|⟨i,hi,rfl,ib⟩
  · simp [forced]
  have ht : insert i B ∈ (X.erase x).powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset hi sb,by rw [card_insert_of_notMem ib,cb]⟩
  obtain ⟨W,sw,cw⟩ := exists_subset_card_eq (outside_ext hu ht)
  rw [← cw]
  apply (force_sub hx hu hf ht sw).trans
  apply card_le_card
  exact fun A ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,((mem_filter.mp ha).2.1).mono_left
    (subset_insert ..)⟩

end Four
end Furedi.Small
