module

public import Erdos643Exact.DensityCap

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
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {w y i : V}

lemma column_cap (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hl : ∀ j ∈ X, degree F j ≤ 0.24*S X.card k)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (k-2))
    (hw : w ∈ X) (hy : y ∈ X) (hi' : i ∈ X) :
    degree (col X k F w y) i ≤
      (0.25+4*(surplus X.card k F w+surplus X.card k F y))*(k*s) := by
  obtain ⟨_,h,_⟩ := tail_space hk ht hn
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  let d := surplus X.card k F w+surplus X.card k F y
  have hd : 0 ≤ d := add_nonneg
    (surplus_nonneg (by omega : 5 ≤ k) (by omega) (erasure_upper (by omega) hi) hu hf hc hw)
    (surplus_nonneg (by omega : 5 ≤ k) (by omega) (erasure_upper (by omega) hi) hu hf hc hy)
  change _ ≤ (0.25+4*d)*(k*s)
  rcases le_or_gt (degree (col X k F w y) i) 0 with g|g
  · exact g.trans (by positivity)
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.cast_pos.mp g)
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  obtain ⟨_,e,wa,ya,_⟩ := mem_filter.mp ha
  have iw : i ≠ w := by rintro rfl; contradiction
  have iy : i ≠ y := by rintro rfl; contradiction
  let D : Finset V := {i,w,y}
  have cd : D.card = 3 := by simp [D,e,iw,iy]
  have sd : D ⊆ X := insert_subset hi' (insert_subset hw (singleton_subset_iff.mpr hy))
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
  let r := ((through (X.powersetCard k) D).card:ℝ)
  have e₀ : r = ((X.card-3).choose (k-3):ℝ) := by
    unfold r through
    rw [card_filter_powersetCard_subset _ _ _ sd (by omega),cd]
  have h₀ : 0 < r := by rw [e₀]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr : r ≤ (k:ℝ)*s := by
    rw [e₀]
    apply le_of_mul_le_mul_left _ hp
    have g₁ := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose (k-3)
      (show X.card-3 ≤ X.card-1 by omega))
    have g₂ : ((k-2:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le ..)
    linarith only [e',mul_le_mul_of_nonneg_left g₁ hp.le,
      mul_le_mul_of_nonneg_left g₂ (mul_pos hp hs).le]
  let a := ((through F D).card:ℝ)/r
  have ha : Dense X k F D a := (div_mul_cancel₀ _ h₀.ne').le
  have ha' : a ≤ 1 := (div_le_one h₀).mpr
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
  have gi := (surplus_le (F := F) (x := i) (by omega : 5 ≤ k) (by omega : 2*k+1 ≤ X.card)).trans
    ((div_le_iff₀ (S_pos (by omega))).mpr (hl i hi'))
  have hD : pointSum (surplus X.card k F) D ≤ 0.24+d := by
    simp only [pointSum,D,Finset.sum_insert (by simp [iw,iy] : i ∉ ({w,y}:Finset V)),
      sum_pair e]
    exact add_le_add gi le_rfl
  have cap := density_cap hk ht hn hu hf hc hi le_rfl (by norm_num) hd sd (by omega) hD ha ha'
  apply c.trans
  exact ((div_le_iff₀ h₀).mp (cap.trans (show 0.24-0.005+4*d ≤ 0.25+4*d by linarith))).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))

end Furedi.Small
