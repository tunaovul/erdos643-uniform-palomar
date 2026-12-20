module

public import Erdos643Exact.JointLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Both kinds of codegrees admit injections into the same four-set filter. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

variable {l₀ : ℝ}

def QuadLimit (X : Finset V) (F : Finset (Finset V)) (l : ℝ) :=
  ∀ D ⊆ X, D.card = 4 → ((through F D).card:ℝ) ≤ l

lemma QuadLimit.common_limit (h : QuadLimit X F l₀) (hu : F ⊆ X.powersetCard k)
    (y z : V) (T : Finset V) (hc : T.card = 3) :
    (through (common X k F y z) T).card ≤ ⌊l₀⌋₊ := by
  rcases (through (common X k F y z) T).eq_empty_or_nonempty with e|⟨A,ha⟩
  · simp [e]
  obtain ⟨ha,ta⟩ := mem_through.mp ha
  obtain ⟨_,ya,_,fa,_⟩ := mem_filter.mp ha
  have s := (insert_subset_insert y ta).trans (mem_powersetCard.mp (hu fa)).1
  have ct : (insert y T).card = 4 := by
    rw [card_insert_of_notMem (fun h => ya (ta h)),hc]
  apply le_trans _ (Nat.le_floor (h _ s ct))
  apply card_le_card_of_injOn (insert y)
  · intro B hb
    obtain ⟨hb,tb⟩ := mem_through.mp hb
    exact mem_through.mpr ⟨(mem_filter.mp hb).2.2.2.1,insert_subset_insert y tb⟩
  · intro B hb C hc e
    simpa [(mem_filter.mp (mem_through.mp hb).1).2.1,(mem_filter.mp (mem_through.mp hc).1).2.1]
      using congrArg (fun Q : Finset V => Q.erase y) e

lemma QuadLimit.pair_limit (h : QuadLimit X F l₀) (ht : 0 ≤ l₀)
    (hw : w ∈ X) (hy : y ∈ X) (hi' : i ∈ X) (hj : j ∈ X) (ne : j ≠ i) :
    degree ((col X k F w y).filter (i ∈ ·)) j ≤ l₀ := by
  rcases le_or_gt (degree ((col X k F w y).filter (i ∈ ·)) j) 0 with g|g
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
  have c : degree ((col X k F w y).filter (i ∈ ·)) j ≤ ((through F D).card:ℝ) := by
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
  exact c.trans (h _ sd cd)

end Furedi.Small
