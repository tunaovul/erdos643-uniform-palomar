module

public import Erdos643Exact.GainDensity

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Four-set density and its normalization. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {b d g H u l : ℝ}

lemma density_quad (hk : 5 ≤ k) (hn : 2*k+2 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (ht : TraceGain X F k u H) (hH : 0 ≤ H)
    (hl : ∀ i ∈ X, surplus X.card k F i ≤ z)
    (hb : ((k-1-4:ℕ):ℝ) ≤ d*((X.card-4:ℕ):ℝ))
    (h : InverseTest k u H (4*z) b g) (he : b+g*d ≤ l) (hl' : 0 ≤ l) :
    QuadLimit X F (l*((X.card-2).choose (k-4):ℝ)) := by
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
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))) hl'

lemma QuadLimit.mono {a : ℝ} (h : QuadLimit X F a) (he : a ≤ b) : QuadLimit X F b :=
  fun U hs e => (h U hs e).trans he

end Furedi.Small
