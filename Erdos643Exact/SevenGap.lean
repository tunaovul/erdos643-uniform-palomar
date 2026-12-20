module

public import Erdos643Exact.SevenTrace

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The degree gap at arbitrarily large sizes and the triple estimate. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma seven_gap (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7) (hx : x ∈ X) (h : 1101 ≤ X.card)
    (hd : degree F x ≤ 0.76*S X.card 7) : degree F x < 0.36*S X.card 7 := by
  have hp := S_pos (show 7 ≤ X.card by omega)
  by_contra! e
  let a := degree F x / S X.card 7
  have h₁ : 0.36 ≤ a := (le_div_iff₀ hp).mpr e
  have h₂ : a ≤ 0.76 := (div_le_iff₀ hp).mpr hd
  have ha : Dense X 7 F {x} a :=
    (dense_point (by omega) hx).mpr (div_mul_cancel₀ _ hp.ne').le
  have he : pointSum (surplus X.card 7 F) {x} ≤ a+0 := by
    rw [pointSum,sum_singleton,add_zero]
    exact surplus_le (by decide : 5 ≤ 7) (by omega)
  have hz : ∀ t d : ℝ, 0 ≤ d → GainLimit X.card t (a+d) → t ≤ a-0.04+5*d := by
    intro t d hd ht
    rcases lt_or_ge t 0.32 with g|g
    · linarith
    rcases le_or_gt t 0.72 with g'|g'
    · linarith only [line7_4 h ht g g',hd]
    linarith only [line7_5 h ht g'.le,h₂]
  have hn' : 1101 ≤ (X.card:ℝ) := by exact_mod_cast h
  have g := density_cap7 (L := 0.006) (q := 157) hn hu hf hc hi
    (singleton_subset_iff.mpr hx) (by rw [card_singleton]; omega) ha (by linarith)
    (seven_trace_avg hn hu hf hc hi he le_rfl hz)
    (by decide) (by rw [card_singleton]; omega) (by norm_num) (by linarith)
  norm_num at g
  linarith only [g]

lemma seven_triple {d a : ℝ} (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7) (h : 521 ≤ X.card)
    (he : pointSum (surplus X.card 7 F) U ≤ limit7 X.card+d)
    (hd : 0 ≤ d) (hs : U ⊆ X) (hU : U.card = 3)
    (ha : Dense X 7 F U a) (ha' : a ≤ 1) :
    a ≤ 0.33+2*d := by
  rw [limit7,ite_eq_right (by omega : ¬ X.card ≤ 320),ite_eq_right (by omega : ¬ X.card ≤ 520)] at he
  split at he
  · have hz : ∀ t d : ℝ, 0 ≤ d → GainLimit X.card t (0.17+d) → t ≤ 0.26+1.3*d := by
      intro t d hd ht
      rcases lt_or_ge t 0.26 with g|g
      · linarith
      linarith only [line7_2 h ht g]
    have hn' : 521 ≤ (X.card:ℝ) := by exact_mod_cast h
    have g := density_cap7 (L := 0.012) (q := 74) hn hu hf hc hi hs (by omega)
      ha ha' (seven_trace_avg hn hu hf hc hi he hd hz)
      (by decide) (by omega) (by norm_num) (by linarith)
    rw [Nat.cast_ofNat] at g
    linarith only [g,hd]
  · have hz : ∀ t d : ℝ, 0 ≤ d → GainLimit X.card t (0.36+d) → t ≤ 0.31+2*d := by
      intro t d hd ht
      rcases lt_or_ge t 0.31 with g|g
      · linarith
      linarith only [line7_3 (by omega) ht g]
    have hn' : 1101 ≤ (X.card:ℝ) := by exact_mod_cast (show 1101 ≤ X.card by omega)
    have g := density_cap7 (L := 0.006) (q := 156) hn hu hf hc hi hs (by omega)
      ha ha' (seven_trace_avg hn hu hf hc hi he hd hz)
      (by decide) (by omega) (by norm_num) (by linarith)
    rw [Nat.cast_ofNat] at g
    linarith only [g]

end Furedi.Small
