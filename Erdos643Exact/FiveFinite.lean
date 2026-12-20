module

public import Erdos643Exact.FiveLowNext
public import Erdos643Exact.FiveLowLast

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Completion of the finite initial segment through 105. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Weighted

lemma five_finite (hn : 53 ≤ X.card) (hr : X.card ≤ 105)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5) : Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rcases le_or_gt (0.30*S X.card 5) (degree F x) with hd|hd
  · exact five_high (by omega) hr hx hu hf hc hi hd
  exfalso
  rcases le_or_gt X.card 60 with h53|h53
  · exact low5_53 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 67 with h61|h61
  · exact low5_61 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 72 with h68|h68
  · exact low5_68 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 74 with h73|h73
  · exact low5_73 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 76 with h75|h75
  · exact low5_75 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 77 with h77|h77
  · exact low5_77 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 78 with h78|h78
  · exact low5_78 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 82 with h79|h79
  · exact low5_79 (by omega) (by omega) hx hu hf hc hi hm hd
  rcases le_or_gt X.card 98 with h83|h83
  · exact low5_83 (by omega) (by omega) hx hu hf hc hi hm hd
  exact low5_99 (by omega) (by omega) hx hu hf hc hi hm hd

theorem upper_five_finite (hn : 11 ≤ X.card) (hr : X.card ≤ 105) : Upper X 5 := by
  apply upper_induction _ (by decide) hn
  intro Y hs hy hi
  rcases le_or_gt Y.card 41 with he|he
  · exact centre_five_base hy he hi
  rcases le_or_gt Y.card 52 with hd|hd
  · exact centre_five_mean he hd hi
  exact five_finite hd ((card_le_card hs).trans hr) hi

#print axioms upper_five_finite
end Furedi.Small
