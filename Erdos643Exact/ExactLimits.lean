module

public import Erdos643Exact.ScoreEntries

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keep the exact number of available completions in both degree estimates. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {g c : ℝ} {f : V → ℝ}
lemma TripleLimit.exact_limit (hk : 4 ≤ k) (hn : k ≤ X.card) (h : TripleLimit X F k f c g)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hf : ∀ i ∈ X, 0 ≤ f i)
    (hs : 0 < s) (he : ((X.card-3).choose (k-3):ℝ) ≤ s)
    (hw : w ∈ X) (hy : y ∈ X) (hi' : i ∈ X) :
    degree (col X k F w y) i ≤
      (c+g*(f w+f y))*s := by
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
  let r := ((through (X.powersetCard k) D).card:ℝ)
  have e₀ : r = ((X.card-3).choose (k-3):ℝ) := by
    unfold r through
    rw [card_filter_powersetCard_subset _ _ _ sd (by omega),cd]
  have h₀ : 0 < r := by rw [e₀]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr : r ≤ s := e₀.le.trans he
  let a := ((through F D).card:ℝ)/r
  have ha : Dense X k F D a := (div_mul_cancel₀ _ h₀.ne').le
  exact c.trans ((div_le_iff₀ h₀ |>.mp (h _ hw _ hy _ hi' e iw iy _ ha)).trans
    (mul_le_mul_of_nonneg_left hr hn₀))


variable {b d H u l : ℝ}
lemma exact_quad (hk : 5 ≤ k) (hn : 2*k+2 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (ht : TraceGain X F k u H) (hH : 0 ≤ H)
    (hl : ∀ i ∈ X, surplus X.card k F i ≤ z)
    (hb : ((k-1-4:ℕ):ℝ) ≤ d*((X.card-4:ℕ):ℝ))
    (h : InverseTest k u H (4*z) b g) (he : b+g*d ≤ l) :
    QuadLimit X F (l*((X.card-4).choose (k-4):ℝ)) := by
  intro U hs e
  let r := ((through (X.powersetCard k) U).card:ℝ)
  have e₀ : r = ((X.card-4).choose (k-4):ℝ) := by
    unfold r through
    rw [card_filter_powersetCard_subset _ _ _ hs (by omega),e]
  have h₀ : 0 < r := by rw [e₀]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let a := ((through F U).card:ℝ)/r
  have ha : Dense X k F U a := (div_mul_cancel₀ _ h₀.ne').le
  have hp : pointSum (surplus X.card k F) U ≤ 4*z+0 := by
    have aux := sum_le_card_nsmul U _ _ fun i hii => hl i (hs hii)
    rw [nsmul_eq_mul,e,Nat.cast_ofNat] at aux
    rwa [add_zero]
  have hr := density_test hk hn hu hf hc hi ht hs (by omega) ha hH hp
    le_rfl (by rw [e]; exact hb) h
  rw [mul_zero,add_zero] at hr
  apply ((div_le_iff₀ h₀).mp (hr.trans he)).trans
  rw [e₀]

end Furedi.Small
