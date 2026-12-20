module

public import Erdos643Exact.DoubleGood

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Start the competing-pair construction by removing three extensions. -/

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

def seedCost (n j : ℕ) := forced (n-1) 3 + padSum (n-3) j

lemma seed (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (h : ¬ TwoExt (outside F x)) :
    ∃ W ⊆ X.erase x, W.card = 3 ∧
      ((missing X 4 F x).filter (Disjoint W)).card + forced (X.card-1) 3 ≤
        (missing X 4 F x).card := by
  unfold TwoExt at h
  push Not at h
  obtain ⟨T,ct,g⟩ := h
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < (through (outside F x) T).card by omega)
  obtain ⟨ha,ta⟩ := mem_through.mp ha
  have ht : T ∈ (X.erase x).powersetCard 3 := mem_powersetCard.mpr
    ⟨ta.trans (mem_powersetCard.mp (outside_sub hu ha)).1,ct⟩
  have hh : 3 ≤ (extSet (X.erase x) (outside F x) T).card := by
    rw [ext_card (by decide) (outside_sub hu) ht]
    omega
  obtain ⟨W,hw,cw⟩ := exists_subset_card_eq hh
  refine ⟨W,hw.trans ((filter_subset ..).trans sdiff_subset),cw,?_⟩
  have a := force_sub hx hu hf ht hw
  rw [cw] at a
  apply le_trans (Nat.add_le_add_left a _)
  apply le_trans _ (card_filter_add_card_filter_not (s := missing X 4 F x) (Disjoint W)).le
  apply Nat.add_le_add_left
  apply card_le_card
  intro A ha
  obtain ⟨ha,_,i,hi⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,fun d => disjoint_left.mp d (mem_inter.mp hi).2 (mem_inter.mp hi).1⟩

lemma greedy_seed (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (h : ¬ TwoExt (outside F x)) (t : ℕ) :
    (∃ j < t, ∃ U ⊆ X.erase x, U.card = 3+2*j ∧ UniqueExt (outside F x) (X.erase x \ U) ∧
      seedCost X.card j ≤ (missing X 4 F x).card) ∨
    ∃ U ⊆ X.erase x, U.card = 3+2*t ∧
      ((missing X 4 F x).filter (Disjoint U)).card + seedCost X.card t ≤ (missing X 4 F x).card := by
  induction t with
  | zero =>
    simpa [seedCost,padSum] using seed hx hu hf h
  | succ t ih =>
    rcases ih with ⟨j,hj,g⟩|⟨U,su,cu,e⟩
    · exact Or.inl ⟨j,by omega,g⟩
    by_cases he : UniqueExt (outside F x) (X.erase x \ U)
    · exact Or.inl ⟨t,by omega,U,su,cu,he,by omega⟩
    obtain ⟨Z,sz,cz,g⟩ := pad_step hx hu hf su he
    rw [cu,show X.card-6-(3+2*t)=X.card-3-6-2*t by omega] at g
    unfold seedCost at *
    exact Or.inr ⟨Z,sz,by omega,by rw [padSum]; omega⟩

end Four
end Furedi.Small
