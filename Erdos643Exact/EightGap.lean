module

public import Erdos643Exact.EightDensity

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The middle degree gap, using unions up to 1500. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

def cutoff8 (n : ℕ) : ℝ := if 1501 ≤ n then 0.295 else 0.16

lemma early_gap8 (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8) (hx : x ∈ X) (hr : X.card ≤ 1500)
    (ha : 0.16*S X.card 8 ≤ degree F x) (hb : degree F x ≤ 0.75*S X.card 8) : False := by
  have h := degree_outside F x
  rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at h
  have h₁ := D_delete (a := 10) (by decide : 2 ≤ 8) (show 8+1 ≤ X.card by omega) (by omega)
  norm_num at h₁
  have hs := S_pos (show 8 ≤ X.card by omega)
  have h₂ : P X.card 8 < 0.03*S X.card 8 := by
    have e : (X.card:ℝ) ≤ 1500 := by exact_mod_cast hr
    linarith only [hs,eight_P (show 8 ≤ X.card by omega),mul_le_mul_of_nonneg_right e hs.le]
  rcases le_or_gt ((missing X 8 F x).card:ℝ) (0.5*S X.card 8) with e|e
  · exact union_gap (a := 0.25) (by decide) (by omega) hx hu hf hc
      (by linarith only [h,hb]) e (by linarith) (by linarith)
  exact union_gap (b := 0.84) (by decide) (by omega) hx hu hf hc
    e.le (by linarith only [h,ha]) (by linarith) (by linarith)

lemma degree_gap8 (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 17 ≤ Z.card → Z.card < X.card → Upper Z 8) (hx : x ∈ X) :
    degree F x < cutoff8 X.card*S X.card 8 ∨ 0.75*S X.card 8 < degree F x := by
  have hp := S_pos (show 8 ≤ X.card by omega)
  by_contra! e
  unfold cutoff8 at e
  split at e
  · rename_i h
    let a := degree F x / S X.card 8
    have h₁ : 0.295 ≤ a := (le_div_iff₀ hp).mpr e.1
    have h₂ : a ≤ 0.75 := (div_le_iff₀ hp).mpr e.2
    have ha : Dense X 8 F {x} a :=
      (dense_point (by omega) hx).mpr (div_mul_cancel₀ _ hp.ne').le
    have he : pointSum (surplus X.card 8 F) {x} ≤ a+0 := by
      rw [pointSum,sum_singleton,add_zero]
      exact surplus_le (by decide : 5 ≤ 8) (by omega)
    have ht : TraceCap X.card a (a-0.026) (10/3) :=
      ⟨fun _ _ hd ht _ h' => middle_chord h₁ h₂ hd ht (h' h)⟩
    have hn' : 1501 ≤ (X.card:ℝ) := by exact_mod_cast h
    have g := density_cap8 (L := 0.005) (q := 187) hn hu hf hc hi ht le_rfl
      (singleton_subset_iff.mpr hx) (by rw [card_singleton]; omega) he ha (by linarith)
      (by decide) (by rw [card_singleton]; omega) (by norm_num) (by linarith)
    norm_num at g
    linarith only [g]
  exact early_gap8 hn hu hf hc hx (by omega) e.1 e.2

end Furedi.Small
