module

public import Erdos643Exact.BranchCover

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A two-point cover is either isolated, part of a triangle, or yields
a small family outside a point with a common pair. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Columns
variable {T : Finset V} {i j l : V} {H : Finset (Finset V)}

lemma three_size (hk : 5 ≤ k) (hu : H ⊆ X.powersetCard (k-1)) (hT : (T : Finset V).card = 3) :
    (through H T).card ≤ (X.card-2).choose (k-4) := by
  apply (through_size hu hT (by omega)).trans
  rw [show k-1-3=k-4 by omega]
  exact Nat.choose_le_choose _ (by omega)

lemma cover_small (hk : 5 ≤ k) (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (hc : Cover H i j) (hd : Cover H i l) (hne : j ≠ l)
    (ha : ¬ Cover H j l) :
    (outside H i).card ≤ (k-1)*(X.card-2).choose (k-4) := by
  unfold Cover at ha
  push Not at ha
  obtain ⟨Z,hz,jz,lz⟩ := ha
  have h : outside H i ⊆ through H {j,l} := by
    intro A hA
    obtain ⟨hA,e⟩ := mem_outside.mp hA
    exact mem_through.mpr ⟨hA, by simp [insert_subset_iff,(hc A hA).resolve_left e,
      (hd A hA).resolve_left e]⟩
  apply (card_le_card h).trans
  apply meeting_step hu hi ⟨Z,hz,by simp [disjoint_insert_left,jz,lz]⟩
  intro x hx
  exact three_size hk hu (by rw [card_insert_of_notMem hx]; simp [hne])

lemma isolated_side (hk : 5 ≤ k) (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (hc : Cover H i j) (ha : ∀ l, l ≠ i → ¬ Cover H j l) :
    (outside H i).card ≤ (k-1)^2*(X.card-2).choose (k-4) := by
  by_cases h : ∀ A ∈ H, i ∈ A
  · have e : outside H i = ∅ := eq_empty_of_forall_notMem fun A hA =>
      (mem_outside.mp hA).2 (h A (mem_outside.mp hA).1)
    simp [e]
  have ij : i ≠ j := by rintro rfl; exact h fun A hA => (hc A hA).elim id id
  have g : ¬ ∀ A ∈ H, j ∈ A := fun hg => ha j ij.symm fun A hA => Or.inl (hg A hA)
  push Not at g
  obtain ⟨Z,hz,jz⟩ := g
  have cz := (mem_powersetCard.mp (hu hz)).2
  rw [sq,mul_assoc,← cz]
  apply meet_bound (fun A hA => hi Z hz A (mem_outside.mp hA).1)
  intro x hx
  rcases eq_or_ne x i with rfl|ne
  · have e : (outside H x).filter (x ∈ ·) = ∅ := by ext; simp
    simp [deg,e]
  have h₀ : (outside H i).filter (x ∈ ·) ⊆ through H {j,x} := by
    intro A hA
    obtain ⟨hA,xa⟩ := mem_filter.mp hA
    obtain ⟨hA,ia⟩ := mem_outside.mp hA
    exact mem_through.mpr ⟨hA,by simp [insert_subset_iff,(hc A hA).resolve_left ia,xa]⟩
  have he := ha x ne
  unfold Cover at he
  push Not at he
  obtain ⟨A,hA,ja,xa⟩ := he
  have jx : j ≠ x := by rintro rfl; contradiction
  rw [cz]
  apply (card_le_card h₀).trans
  apply meeting_step hu hi ⟨A,hA,by simp [disjoint_insert_left,ja,xa]⟩
  intro y hy
  exact three_size hk hu (by rw [card_insert_of_notMem hy]; simp [jx])

end Furedi.Small
