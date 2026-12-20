module

public import Erdos643Exact.ScoreBound

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Removing a forced point in each branching witness. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

variable {M : ℕ}

lemma trim_meet {Z : Finset V} (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (hz : Z ∈ H) (iz : i ∈ Z)
    {G : Finset (Finset V)} (hg : G ⊆ outside H i)
    (hd : ∀ j ∈ Z, j ≠ i → deg G j ≤ M) : G.card ≤ (k-2)*M := by
  have e : (Z.erase i).card = k-2 := by
    rw [card_erase_of_mem iz,(mem_powersetCard.mp (hu hz)).2]; omega
  rw [← e]
  apply meet_bound
  · intro A ha
    obtain ⟨ha,ia⟩ := mem_outside.mp (hg ha)
    obtain ⟨j,hj⟩ := hi Z hz A ha
    obtain ⟨jz,ja⟩ := mem_inter.mp hj
    exact ⟨j,mem_inter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; contradiction,jz⟩,ja⟩⟩
  exact fun j hj => hd j (mem_erase.mp hj).2 (mem_erase.mp hj).1

lemma cover_trim (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (lim : ∀ T : Finset V, T.card = 3 → (through H T).card ≤ M)
    (hc : Cover H i j) (hd : Cover H i l) (hne : j ≠ l)
    (ha : ¬ Cover H j l) :
    (outside H i).card ≤ (k-2)*M := by
  unfold Cover at ha
  push Not at ha
  obtain ⟨Z,hz,jz,lz⟩ := ha
  apply trim_meet hu hi hz ((hc Z hz).resolve_right jz) (Subset.refl _)
  intro x hx _
  have xj : x ≠ j := by rintro rfl; contradiction
  have xl : x ≠ l := by rintro rfl; contradiction
  apply le_trans _ (lim {x,j,l} (by simp [xj,xl,hne]))
  apply card_le_card
  intro A hA
  obtain ⟨hA,xa⟩ := mem_filter.mp hA
  obtain ⟨hA,e⟩ := mem_outside.mp hA
  exact mem_through.mpr ⟨hA,by simp [insert_subset_iff,xa,(hc A hA).resolve_left e,
      (hd A hA).resolve_left e]⟩

lemma isolated_trim (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (lim : ∀ T : Finset V, T.card = 3 → (through H T).card ≤ M)
    (hc : Cover H i j) (ha : ∀ l, l ≠ i → ¬ Cover H j l) :
    (outside H i).card ≤ (k-2)^2*M := by
  by_cases h : ∀ A ∈ H, i ∈ A
  · have e : outside H i = ∅ := eq_empty_of_forall_notMem fun A hA =>
      (mem_outside.mp hA).2 (h A (mem_outside.mp hA).1)
    simp [e]
  have ij : i ≠ j := by rintro rfl; exact h fun A hA => (hc A hA).elim id id
  have g : ¬ ∀ A ∈ H, j ∈ A := fun hg => ha j ij.symm fun A hA => Or.inl (hg A hA)
  push Not at g
  obtain ⟨Z,hz,jz⟩ := g
  rw [sq,mul_assoc]
  apply trim_meet hu hi hz ((hc Z hz).resolve_right jz) (Subset.refl _)
  intro x hx ne
  have he := ha x ne
  unfold Cover at he
  push Not at he
  obtain ⟨A,hA,ja,xa⟩ := he
  apply trim_meet hu hi hA ((hc A hA).resolve_right ja) (filter_subset ..)
  intro y hy _
  have yj : y ≠ j := by rintro rfl; contradiction
  have yx : y ≠ x := by rintro rfl; contradiction
  have xj : x ≠ j := by rintro rfl; contradiction
  apply le_trans _ (lim {y,x,j} (by simp [yx,yj,xj]))
  apply card_le_card
  intro B hb
  obtain ⟨hb,yb⟩ := mem_filter.mp hb
  obtain ⟨hb,xb⟩ := mem_filter.mp hb
  obtain ⟨hb,ib⟩ := mem_outside.mp hb
  exact mem_through.mpr ⟨hb,by simp [insert_subset_iff,yb,xb,(hc B hb).resolve_left ib]⟩

end Furedi.Small
