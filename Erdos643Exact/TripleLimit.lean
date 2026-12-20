module

public import Erdos643Exact.QuadLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Passing an affine triple-density bound to columns. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

variable {g c : ℝ} {f : V → ℝ}

def TripleLimit (X : Finset V) (F : Finset (Finset V)) (k : ℕ) (f : V → ℝ) (c g : ℝ) :=
  ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, w ≠ y → i ≠ w → i ≠ y →
    ∀ a, Dense X k F {i,w,y} a → a ≤ c+g*(f w+f y)

lemma TripleLimit.col_limit (hk : 4 ≤ k) (hn : k ≤ X.card) (h : TripleLimit X F k f c g)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hf : ∀ i ∈ X, 0 ≤ f i)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (k-2))
    (hw : w ∈ X) (hy : y ∈ X) (hi' : i ∈ X) :
    degree (col X k F w y) i ≤
      (c+g*(f w+f y))*(((k-2:ℕ):ℝ)*s) := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hn₀ : 0 ≤ c+g*(f w+f y) := add_nonneg hc
    (mul_nonneg hg (add_nonneg (hf _ hw) (hf _ hy)))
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
  have hr : r ≤ ((k-2:ℕ):ℝ)*s := by
    rw [e₀]
    apply le_of_mul_le_mul_left _ hp
    have g₁ := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose (k-3)
      (show X.card-3 ≤ X.card-1 by omega))
    linarith only [e',mul_le_mul_of_nonneg_left g₁ hp.le]
  let a := ((through F D).card:ℝ)/r
  have ha : Dense X k F D a := (div_mul_cancel₀ _ h₀.ne').le
  exact c.trans ((div_le_iff₀ h₀ |>.mp (h _ hw _ hy _ hi' e iw iy _ ha)).trans
    (mul_le_mul_of_nonneg_left hr hn₀))

end Furedi.Small
