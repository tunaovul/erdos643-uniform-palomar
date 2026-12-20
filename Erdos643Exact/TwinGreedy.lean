module

public import Erdos643Exact.OrdinaryCount

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Add disjoint competing pairs until their endpoints form a cover. -/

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

def padSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => padSum n j + (n-6-2*j).choose 2

lemma pad_step (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (su : U ⊆ X.erase x) (h : ¬ UniqueExt (outside F x) (X.erase x \ U)) :
    ∃ Z ⊆ X.erase x, Z.card = U.card+2 ∧
      ((missing X 4 F x).filter (Disjoint Z)).card + (X.card-6-U.card).choose 2 ≤
        ((missing X 4 F x).filter (Disjoint U)).card := by
  have e : ∃ a ∈ X.erase x \ U, ∃ b ∈ X.erase x \ U, Twin (outside F x) a b := by
    by_contra! hh
    exact h (unique_of_no_twin hh)
  obtain ⟨p,hp,q,hq,g⟩ := e
  obtain ⟨hp,pu⟩ := mem_sdiff.mp hp
  obtain ⟨hq,qu⟩ := mem_sdiff.mp hq
  have a := g.pad hx hu hf U pu qu (fun xu => (mem_erase.mp (su xu)).1 rfl)
  have ne := g.1
  refine ⟨insert p (insert q U),insert_subset hp (insert_subset hq su),
    by rw [card_insert_of_notMem (by simp [ne,pu]),card_insert_of_notMem qu],?_⟩
  have f := card_filter_add_card_filter_not (s := (missing X 4 F x).filter (Disjoint U))
    (fun A => p ∈ A ∨ q ∈ A)
  have d : (missing X 4 F x).filter (Disjoint (insert p (insert q U))) =
      ((missing X 4 F x).filter (Disjoint U)).filter (fun A => ¬ (p ∈ A ∨ q ∈ A)) := by
    ext; simp; tauto
  rw [d]
  omega

def Window (X : Finset V) (F : Finset (Finset V)) (x : V) (j : ℕ) :=
  ∃ U ⊆ X.erase x, U.card = 2*j ∧ UniqueExt (outside F x) (X.erase x \ U) ∧
    padSum X.card j ≤ (missing X 4 F x).card

lemma pad_greedy (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F) (t : ℕ) :
    (∃ j < t, Window X F x j) ∨
    ∃ U ⊆ X.erase x, U.card = 2*t ∧
      ((missing X 4 F x).filter (Disjoint U)).card + padSum X.card t ≤ (missing X 4 F x).card := by
  induction t with
  | zero => exact Or.inr ⟨∅,empty_subset _,by simp,by simp [padSum]⟩
  | succ t ih =>
    rcases ih with ⟨j,hj,g⟩|⟨U,su,cu,h⟩
    · exact Or.inl ⟨j,by omega,g⟩
    by_cases he : UniqueExt (outside F x) (X.erase x \ U)
    · exact Or.inl ⟨t,by omega,U,su,cu,he,by omega⟩
    obtain ⟨Z,sz,cz,g⟩ := pad_step hx hu hf su he
    rw [cu] at g
    exact Or.inr ⟨Z,sz,by omega,by rw [padSum]; omega⟩

end Four
end Furedi.Small
