module

public import Erdos643Exact.ColumnSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A triple through which the family has density at least one quarter. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {w y z : V} {s : ℝ}

def Dense (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (D : Finset V) (a : ℝ) :=
  a * ((through (X.powersetCard k) D).card : ℝ) ≤ (through F D).card

theorem dense_triple (hk : 32 ≤ k) (hn : farLimit k ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) :
    ∃ D ⊆ X, D.card = 3 ∧ Dense X k F D (1/4) := by
  have hv := Local.cube_space hk (Local.far_space hk hn).2
  let s : ℝ := (X.card.choose (k-2) : ℝ) / X.card
  have hn₀ : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hn₀
  have he : (X.card:ℝ)*s = X.card.choose (k-2) := by unfold s; field_simp
  obtain ⟨w,hw,y,hy,i,hi,h⟩ := large_column hk hn hu hf hc hs he
  have d : 0 < degree (col X k F w y) i := lt_of_le_of_lt (by positivity) h
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.cast_pos.mp d)
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  obtain ⟨_,e,wa,ya,_⟩ := mem_filter.mp ha
  have iw : i ≠ w := by rintro rfl; contradiction
  have iy : i ≠ y := by rintro rfl; contradiction
  let D : Finset V := {i,w,y}
  have cd : D.card = 3 := by simp [D,e,iw,iy]
  have sd : D ⊆ X := insert_subset hi (insert_subset hw (singleton_subset_iff.mpr hy))
  refine ⟨D,sd,cd,?_⟩
  have c : degree (col X k F w y) i ≤ ((through F D).card:ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun B => insert y (insert w B))
    · intro B hb
      obtain ⟨hb,ib⟩ := mem_filter.mp hb
      exact mem_through.mpr ⟨(mem_filter.mp hb).2.2.2.2, by simp [D,insert_subset_iff,ib]⟩
    · intro B hb C hc' hbc
      obtain ⟨_,_,wb,yb,_⟩ := mem_filter.mp (mem_filter.mp hb).1
      obtain ⟨_,_,wc,yc,_⟩ := mem_filter.mp (mem_filter.mp hc').1
      simpa [wb,yb,wc,yc,e.symm] using
        congrArg (fun A : Finset V => (A.erase y).erase w) hbc
  have e' := S_mul (show 1 ≤ k-2 by omega) (show k-2 ≤ X.card by omega)
  rw [S,N,← he,show k-2-1=k-3 by omega] at e'
  have g : ((X.card-3).choose (k-3) : ℝ) ≤ (k:ℝ)*s := by
    apply le_of_mul_le_mul_left _ hn₀
    have g₁ := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose (k-3)
      (show X.card-3 ≤ X.card-1 by omega))
    have g₂ : ((k-2:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le ..)
    linarith only [e',mul_le_mul_of_nonneg_left g₁ hn₀.le,
      mul_le_mul_of_nonneg_left g₂ (mul_pos hn₀ hs).le]
  unfold Dense through
  rw [card_filter_powersetCard_subset _ _ _ sd (by omega),cd]
  unfold through at c
  linarith only [g,h,c]

end Furedi.Columns
