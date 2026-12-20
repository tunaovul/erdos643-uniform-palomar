module

public import Erdos643Exact.SixStrip

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The rank-six gap above the crossing range. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma six_gap (hn : 458 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hd : degree F x ≤ 0.72*S X.card 6) : degree F x < 0.37*S X.card 6 := by
  have hp := S_pos (show 6 ≤ X.card by omega)
  by_contra! e
  let a := degree F x / S X.card 6
  let v : ℝ := ((X.card-1:ℕ):ℝ)
  have h₁ : 0.37 ≤ a := (le_div_iff₀ hp).mpr e
  have h₂ : a ≤ 0.72 := (div_le_iff₀ hp).mpr hd
  have ha : Dense X 6 F {x} a :=
    (dense_point (by omega) hx).mpr (div_mul_cancel₀ _ hp.ne').le
  have h : 457 ≤ v := by unfold v; exact_mod_cast (show 457 ≤ X.card-1 by omega)
  have hv : 5/v ≤ 0.011 := by rw [div_le_iff₀ (by linarith)]; linarith
  have he : pointSum (surplus X.card 6 F) {x} ≤ a-5/v := by
    rw [pointSum,sum_singleton,surplus_ratio (by decide) (by omega)]
    norm_num only [show 6-1=5 by decide,Nat.cast_ofNat]
    exact le_rfl
  have h₃ : (∑ j ∈ X \ {x}, surplus X.card 6 F j) ≤ 1-a+0.011 := by
    have he' := sum_sdiff (f := surplus X.card 6 F) (singleton_subset_iff.mpr hx)
    rw [sum_singleton,surplus_ratio (by decide) (by omega)] at he'
    norm_num only [show 6-1=5 by decide,Nat.cast_ofNat] at he'
    unfold a v at *
    linarith only [he',hv,surplus_sum (by decide : 5 ≤ 6) (by omega) hu hc]
  have ht := strip_gain6 hn hu hf hc hi
  rcases le_or_gt a 0.60 with hl|hl
  · have g := gain_average (c := a-0.023) (g := 2.2) (d := 0.006)
      (by decide) (by omega) hu hf hc hi ht (singleton_subset_iff.mpr hx)
      (by simp) ha (by norm_num) he (by
        rw [card_singleton]
        norm_num only [show 6-1-1=4 by decide,Nat.cast_ofNat]
        unfold v at h
        linarith only [h,h₁,h₃])
      (fun _ _ h' l => (six_lines hn h' l).1 h₁ hl)
    linarith only [g]
  · have g := gain_average (c := a-0.015) (g := 4.1) (d := 0.0036)
      (by decide) (by omega) hu hf hc hi ht (singleton_subset_iff.mpr hx)
      (by simp) ha (by norm_num) he (by
        rw [card_singleton]
        norm_num only [show 6-1-1=4 by decide,Nat.cast_ofNat]
        unfold v at h
        linarith only [h,hl,h₃])
      (fun _ _ h' l => (six_lines hn h' l).2 hl.le h₂)
    linarith only [g]

end Furedi.Small
