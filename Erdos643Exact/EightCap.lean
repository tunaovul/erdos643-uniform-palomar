module

public import Erdos643Exact.EightGap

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

variable {w y i : V}

lemma column_cap8 (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 2*8+1 ≤ Z.card → Z.card < X.card → Upper Z 8)
    (hl : ∀ j ∈ X, degree F j ≤ cutoff8 X.card*S X.card 8)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (8-2))
    (hw : w ∈ X) (hy : y ∈ X) (hi' : i ∈ X) :
    degree (col X 8 F w y) i ≤
      (0.26+1.5*(surplus X.card 8 F w+surplus X.card 8 F y))*(6*s) := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  let d := surplus X.card 8 F w+surplus X.card 8 F y
  have hd : 0 ≤ d := add_nonneg
    (surplus_nonneg (by omega : 5 ≤ 8) (by omega) (erasure_upper (by omega) hi) hu hf hc hw)
    (surplus_nonneg (by omega : 5 ≤ 8) (by omega) (erasure_upper (by omega) hi) hu hf hc hy)
  change _ ≤ (0.26+1.5*d)*(6*s)
  rcases le_or_gt (degree (col X 8 F w y) i) 0 with g|g
  · exact g.trans (by positivity)
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.cast_pos.mp g)
  obtain ⟨ha,ia⟩ := mem_filter.mp ha
  obtain ⟨_,e,wa,ya,_⟩ := mem_filter.mp ha
  have iw : i ≠ w := by rintro rfl; contradiction
  have iy : i ≠ y := by rintro rfl; contradiction
  let D : Finset V := {i,w,y}
  have cd : D.card = 3 := by simp [D,e,iw,iy]
  have sd : D ⊆ X := insert_subset hi' (insert_subset hw (singleton_subset_iff.mpr hy))
  have c : degree (col X 8 F w y) i ≤ ((through F D).card:ℝ) := by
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
  have e' := S_mul (show 1 ≤ 8-2 by omega) (show 8-2 ≤ X.card by omega)
  rw [S,N,← he,show 8-2-1=8-3 by omega] at e'
  let r := ((through (X.powersetCard 8) D).card:ℝ)
  have e₀ : r = ((X.card-3).choose (8-3):ℝ) := by
    unfold r through
    rw [card_filter_powersetCard_subset _ _ _ sd (by omega),cd]
  have h₀ : 0 < r := by rw [e₀]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr : r ≤ (6:ℝ)*s := by
    rw [e₀]
    apply le_of_mul_le_mul_left _ hp
    have g₁ := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose (8-3)
      (show X.card-3 ≤ X.card-1 by omega))
    have g₂ : ((8-2:ℕ):ℝ) ≤ 6 := by norm_num
    linarith only [e',mul_le_mul_of_nonneg_left g₁ hp.le,
      mul_le_mul_of_nonneg_left g₂ (mul_pos hp hs).le]
  let a := ((through F D).card:ℝ)/r
  have ha : Dense X 8 F D a := (div_mul_cancel₀ _ h₀.ne').le
  have ha' : a ≤ 1 := (div_le_one h₀).mpr
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
  have gi := (surplus_le (F := F) (x := i) (by omega : 5 ≤ 8) (by omega : 2*8+1 ≤ X.card)).trans
    ((div_le_iff₀ (S_pos (by omega))).mpr (hl i hi'))
  have hD : pointSum (surplus X.card 8 F) D ≤ cutoff8 X.card+d := by
    simp only [pointSum,D,Finset.sum_insert (by simp [iw,iy] : i ∉ ({w,y}:Finset V)),
      sum_pair e]
    exact add_le_add gi le_rfl
  have cap : a ≤ 0.26+1.5*d := by
    unfold cutoff8 at hD
    split at hD
    · rename_i h'
      have ht : TraceCap X.card 0.295 0.244 1.5 :=
        ⟨fun _ _ hd ht _ hl => late_chord hd ht (hl h')⟩
      have hn' : 1501 ≤ (X.card:ℝ) := by exact_mod_cast h'
      have g := density_cap8 (L := 0.005) (q := 187) hn hu hf hc hi ht hd sd
        (by omega) hD ha ha' (by decide) (by omega) (by norm_num) (by linarith)
      rw [Nat.cast_ofNat] at g
      linarith only [g]
    · have ht : TraceCap X.card 0.16 0.23 1.25 :=
        ⟨fun _ _ hd ht hl _ => early_chord hd ht hl⟩
      have hn' : 601 ≤ (X.card:ℝ) := by exact_mod_cast hn
      have g := density_cap8 (L := 0.012) (q := 74) hn hu hf hc hi ht hd sd
        (by omega) hD ha ha' (by decide) (by omega) (by norm_num) (by linarith)
      rw [Nat.cast_ofNat] at g
      linarith only [g,hd]
  apply c.trans
  exact ((div_le_iff₀ h₀).mp cap).trans (mul_le_mul_of_nonneg_left hr (by positivity))

end Furedi.Small
