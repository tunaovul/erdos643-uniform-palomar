module

public import Erdos643Exact.SevenCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform trace density also controls the pair degrees within each column. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

lemma pair_cap7 (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hl : ∀ j ∈ X, surplus X.card 7 F j ≤ limit7 X.card)
    (hr : X.card ≤ 520) (hw : w ∈ X) (hy : y ∈ X) (hi' : i ∈ X) (hj : j ∈ X) (ne : j ≠ i) :
    degree ((col X 7 F w y).filter (i ∈ ·)) j ≤
      uniform7 X.card*((X.card-2).choose (7-4):ℝ) := by
  have ht := uniform_pos X.card
  rcases le_or_gt (degree ((col X 7 F w y).filter (i ∈ ·)) j) 0 with g|g
  · exact g.trans (by positivity)
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.cast_pos.mp g)
  obtain ⟨ha,ja⟩ := mem_filter.mp ha
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  obtain ⟨_,e,wa,ya,_⟩ := mem_filter.mp ha
  have iw : i ≠ w := by rintro rfl; contradiction
  have iy : i ≠ y := by rintro rfl; contradiction
  have jw : j ≠ w := by rintro rfl; contradiction
  have jy : j ≠ y := by rintro rfl; contradiction
  let D : Finset V := {j,i,w,y}
  have cd : D.card = 4 := by simp [D,e,iw,iy,ne,jw,jy]
  have sd : D ⊆ X := insert_subset hj
    (insert_subset hi' (insert_subset hw (singleton_subset_iff.mpr hy)))
  have c : degree ((col X 7 F w y).filter (i ∈ ·)) j ≤ ((through F D).card:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun B => insert y (insert w B))
    · intro B hb
      obtain ⟨hb,jb⟩ := mem_filter.mp hb
      obtain ⟨hb,ib⟩ := mem_filter.mp hb
      exact mem_through.mpr ⟨(mem_filter.mp hb).2.2.2.2, by simp [D,insert_subset_iff,ib,jb]⟩
    · intro B hb C hc' hbc
      obtain ⟨_,_,wb,yb,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1
      obtain ⟨_,_,wc,yc,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hc').1).1
      simpa [wb,yb,wc,yc,e.symm] using
        congrArg (fun A : Finset V => (A.erase y).erase w) hbc
  apply c.trans
  apply (seven_uniform hn hu hf hc hi hl hr sd (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [through,card_filter_powersetCard_subset _ _ _ sd (by omega),cd]
  exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))

end Furedi.Small
