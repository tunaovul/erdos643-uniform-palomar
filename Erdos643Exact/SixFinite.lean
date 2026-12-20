module

public import Erdos643Exact.SixLow

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The bounded crossing range at rank six. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma six_finite (hn : 74 ≤ X.card) (hr : X.card ≤ 457) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hm : MaxDegree F X x) (hd : degree F x ≤ 0.45*S X.card 6) : False := by
  have h0 := surplus_nonneg (by decide : 5 ≤ 6) (by omega) (erasure_upper (by omega) hi) hu hf hc hx
  have aux {z : ℝ} (h : surplus X.card 6 F x ≤ z) : ∀ i ∈ X, surplus X.card 6 F i ≤ z :=
    fun i hii => (div_le_div_of_nonneg_right (sub_le_sub (hm i hii) le_rfl)
      (S_pos (show 6 ≤ X.card by omega)).le).trans h
  rcases le_or_gt X.card 107 with q0|q0
  · have hl : 74 ≤ X.card := by omega
    have hr' : X.card ≤ 107 := by omega
    have g := six_cross (i := 73) (j := 106) (z := 0) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact g.not_ge h0
  rcases le_or_gt X.card 116 with q1|q1
  · have hl : 108 ≤ X.card := by omega
    have hr' : X.card ≤ 116 := by omega
    have g := six_cross (i := 107) (j := 115) (z := 0) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact g.not_ge h0
  rcases le_or_gt X.card 118 with q2|q2
  · have hl : 117 ≤ X.card := by omega
    have hr' : X.card ≤ 118 := by omega
    have g := six_cross (i := 116) (j := 117) (z := 0) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact g.not_ge h0
  rcases le_or_gt X.card 119 with q3|q3
  · have hl : 119 ≤ X.card := by omega
    have hr' : X.card ≤ 119 := by omega
    have g := six_cross (i := 118) (j := 118) (z := 0.001) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_119 hl hr' hu hf hc hi (aux g.le)
  rcases le_or_gt X.card 124 with q4|q4
  · have hl : 120 ≤ X.card := by omega
    have hr' : X.card ≤ 124 := by omega
    have g := six_cross (i := 119) (j := 123) (z := 0.007) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_120 hl hr' hu hf hc hi (aux g.le)
  rcases le_or_gt X.card 140 with q5|q5
  · have hl : 125 ≤ X.card := by omega
    have hr' : X.card ≤ 140 := by omega
    have g := six_cross (i := 124) (j := 139) (z := 0.026) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_125 hl hr' hu hf hc hi (aux g.le)
  rcases le_or_gt X.card 177 with q6|q6
  · have hl : 141 ≤ X.card := by omega
    have hr' : X.card ≤ 177 := by omega
    have g := six_cross (i := 140) (j := 176) (z := 0.065) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_141 hl hr' hu hf hc hi (aux g.le)
  rcases le_or_gt X.card 241 with q7|q7
  · have hl : 178 ≤ X.card := by omega
    have hr' : X.card ≤ 241 := by omega
    have g := six_cross (i := 177) (j := 240) (z := 0.122) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_178 hl hr' hu hf hc hi (aux g.le)
  rcases le_or_gt X.card 302 with q8|q8
  · have hl : 242 ≤ X.card := by omega
    have hr' : X.card ≤ 302 := by omega
    have g := six_cross (i := 241) (j := 301) (z := 0.17) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_242 hl hr' hu hf hc hi (aux g.le)
  rcases le_or_gt X.card 332 with q9|q9
  · have hl : 303 ≤ X.card := by omega
    have hr' : X.card ≤ 332 := by omega
    have g := six_cross (i := 302) (j := 331) (z := 0.19) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_303 hl hr' hu hf hc hi (aux g.le)
  rcases le_or_gt X.card 401 with q10|q10
  · have hl : 333 ≤ X.card := by omega
    have hr' : X.card ≤ 401 := by omega
    have g := six_cross (i := 332) (j := 400) (z := 0.272) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_333 hl hr' hu hf hc hi (aux g.le)
  · have hl : 402 ≤ X.card := by omega
    have hr' : X.card ≤ 457 := by omega
    have g := six_cross (i := 401) (j := 456) (z := 0.36) hn hl hr' (by decide)
      (by decide) hx hu hf hc hi hm hd (by norm_num) (by norm_num) (by norm_num)
    exact Weighted.low6_402 hl hr' hu hf hc hi (aux g.le)

end Furedi.Small
