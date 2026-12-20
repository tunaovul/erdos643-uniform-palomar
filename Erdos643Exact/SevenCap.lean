module

public import Erdos643Exact.SevenGap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bound every point degree in each column, retaining the two excesses. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {w y i j : V}

def point7 (n : ℕ) (d : ℝ) : ℝ := if n ≤ 520 then uniform7 n else 0.33+2*d

lemma uniform_pos (n : ℕ) : 0 < uniform7 n := by unfold uniform7; split <;> norm_num

lemma column_cap7 (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 2*7+1 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hl : ∀ j ∈ X, surplus X.card 7 F j ≤ limit7 X.card)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (7-2))
    (hw : w ∈ X) (hy : y ∈ X) (hi' : i ∈ X) :
    degree (col X 7 F w y) i ≤
      point7 X.card (surplus X.card 7 F w+surplus X.card 7 F y)*(5*s) := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  let d := surplus X.card 7 F w+surplus X.card 7 F y
  have hd : 0 ≤ d := add_nonneg
    (surplus_nonneg (by omega : 5 ≤ 7) (by omega) (erasure_upper (by omega) hi) hu hf hc hw)
    (surplus_nonneg (by omega : 5 ≤ 7) (by omega) (erasure_upper (by omega) hi) hu hf hc hy)
  have hn₀ : 0 ≤ point7 X.card d := by
    unfold point7
    split
    · exact (uniform_pos _).le
    positivity
  change _ ≤ point7 X.card d*(5*s)
  rcases le_or_gt (degree (col X 7 F w y) i) 0 with g|g
  · exact g.trans (by positivity)
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.cast_pos.mp g)
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  obtain ⟨_,e,wa,ya,_⟩ := mem_filter.mp ha
  have iw : i ≠ w := by rintro rfl; contradiction
  have iy : i ≠ y := by rintro rfl; contradiction
  let D : Finset V := {i,w,y}
  have cd : D.card = 3 := by simp [D,e,iw,iy]
  have sd : D ⊆ X := insert_subset hi' (insert_subset hw (singleton_subset_iff.mpr hy))
  have c : degree (col X 7 F w y) i ≤ ((through F D).card:ℝ) := by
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
  have e' := S_mul (show 1 ≤ 7-2 by omega) (show 7-2 ≤ X.card by omega)
  rw [S,N,← he,show 7-2-1=7-3 by omega] at e'
  let r := ((through (X.powersetCard 7) D).card:ℝ)
  have e₀ : r = ((X.card-3).choose (7-3):ℝ) := by
    unfold r through
    rw [card_filter_powersetCard_subset _ _ _ sd (by omega),cd]
  have h₀ : 0 < r := by rw [e₀]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr : r ≤ (5:ℝ)*s := by
    rw [e₀]
    apply le_of_mul_le_mul_left _ hp
    have g₁ := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose (7-3)
      (show X.card-3 ≤ X.card-1 by omega))
    have g₂ : ((7-2:ℕ):ℝ) ≤ 5 := by norm_num
    linarith only [e',mul_le_mul_of_nonneg_left g₁ hp.le,
      mul_le_mul_of_nonneg_left g₂ (mul_pos hp hs).le]
  let a := ((through F D).card:ℝ)/r
  have ha : Dense X 7 F D a := (div_mul_cancel₀ _ h₀.ne').le
  have ha' : a ≤ 1 := (div_le_one h₀).mpr
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
  have hD : pointSum (surplus X.card 7 F) D ≤ limit7 X.card+d := by
    simp only [pointSum,D,Finset.sum_insert (by simp [iw,iy] : i ∉ ({w,y}:Finset V)),
      sum_pair e]
    exact add_le_add (hl i hi') le_rfl

  apply c.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hn₀)
  unfold point7
  split
  · exact seven_uniform hn hu hf hc hi hl (by omega) sd (by omega)
  exact (div_le_iff₀ h₀).mp (seven_triple hn hu hf hc hi (by omega) hD hd sd cd ha ha')

end Furedi.Small

