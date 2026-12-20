module

public import Erdos643Exact.SixGap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cover bounds with a prescribed limit on the degree of a triple. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

variable {M : ℕ}

lemma no_pair_size_lim (hk : 5 ≤ k) (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (lim : ∀ T : Finset V, T.card = 3 → (through H T).card ≤ M)
    (ha : ∀ i j, ¬ Cover H i j) :
    H.card ≤ 3*(k-1)^2*M ∨
    H.card ≤ (k-1)^4*(X.card-3).choose (k-5) := by
  by_cases e : ∀ T : Finset V, T.card < 4 → ∃ Z ∈ H, Disjoint T Z
  · right
    have h := branching hu hi (by omega : 4 ≤ k-1) e (T := ∅) (by simp)
    simp only [through,empty_subset,filter_true,card_empty,Nat.sub_zero,
      show k-1-4=k-5 by omega] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  push Not at e
  obtain ⟨U,hc,hU⟩ := e
  left
  rw [sq,mul_assoc,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ (show U.card ≤ 3 by omega))
  apply meet_bound (fun A hA => not_disjoint_iff_nonempty_inter.mp (hU A hA))
  intro i _
  have h := ha i i
  unfold Cover at h
  push Not at h
  obtain ⟨A,hA,ia,_⟩ := h
  have eq : H.filter (i ∈ ·) = through H {i} := by ext; simp
  rw [deg,eq]
  apply meeting_step hu hi ⟨A,hA,by simp [ia]⟩
  intro j hj
  have ce : (insert j {i} : Finset V).card = 2 := by rw [card_insert_of_notMem hj]; simp
  apply meeting_step hu hi (avoid_two ha ce)
  intro l hl
  have c : (insert l (insert j {i}) : Finset V).card = 3 := by rw [card_insert_of_notMem hl,ce]
  exact lim _ c

lemma cover_small_lim (_hk : 5 ≤ k) (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (lim : ∀ T : Finset V, T.card = 3 → (through H T).card ≤ M)
    (hc : Cover H i j) (hd : Cover H i l) (hne : j ≠ l)
    (ha : ¬ Cover H j l) :
    (outside H i).card ≤ (k-1)*M := by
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
  exact lim _ (by rw [card_insert_of_notMem hx]; simp [hne])

lemma isolated_side_lim (_hk : 5 ≤ k) (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (lim : ∀ T : Finset V, T.card = 3 → (through H T).card ≤ M)
    (hc : Cover H i j) (ha : ∀ l, l ≠ i → ¬ Cover H j l) :
    (outside H i).card ≤ (k-1)^2*M := by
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
  exact lim _ (by rw [card_insert_of_notMem hy]; simp [jx])

end Furedi.Small

