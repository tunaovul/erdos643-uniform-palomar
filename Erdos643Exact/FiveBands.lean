module

public import Erdos643Exact.BandTest

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The four intermediate intervals at rank five. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Middle Weighted

lemma five_tail (hn : 106 ≤ X.card)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5) : Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rcases le_or_gt (0.8*S X.card 5) (degree F x) with h|h
  · exact five_finish hn hx hu hf hc hi h
  exfalso
  have a : Band 105 0.65 0.8 0.715 2.6 0.447 0.118 := by constructor <;> norm_num
  have b : Band 124 0.61 0.8 0.605 2.83 0.474 0.1 := by constructor <;> norm_num
  have c : Band 141 0.58 0.8 0.532 3.01 0.495 0.087 := by constructor <;> norm_num
  have d : Band 150 0.56 0.65 0.5 3.2 0.51 0.082 := by constructor <;> norm_num
  have ha : degree F x < 0.65*S X.card 5 := lt_of_not_ge fun hh =>
    a.test (by decide) hn hx hu hf hc hi hh h.le
  rcases le_or_gt X.card 124 with h₁|h₁
  · exact low5_106 hn h₁ hx hu hf hc hi hm ha
  have hb : degree F x < 0.61*S X.card 5 := lt_of_not_ge fun hh =>
    b.test (by decide) h₁ hx hu hf hc hi hh h.le
  rcases le_or_gt X.card 141 with h₂|h₂
  · exact low5_125 h₁ h₂ hx hu hf hc hi hm hb
  have hc' : degree F x < 0.58*S X.card 5 := lt_of_not_ge fun hh =>
    c.test (by decide) h₂ hx hu hf hc hi hh h.le
  rcases le_or_gt X.card 150 with h₃|h₃
  · exact low5_142 h₂ h₃ hx hu hf hc hi hm hc'
  have hd : degree F x < 0.56*S X.card 5 := lt_of_not_ge fun hh =>
    d.test (by decide) h₃ hx hu hf hc hi hh ha.le
  rcases le_or_gt X.card 163 with h₄|h₄
  · exact low5_151 h₃ h₄ hx hu hf hc hi hm hd
  rcases le_or_gt X.card 201 with h₅|h₅
  · exact low5_164 h₄ h₅ hx hu hf hc hi hm hd
  exact low5_202 h₅ hx hu hf hc hi hm hd

end Furedi.Small
