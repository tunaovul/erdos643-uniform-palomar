module

public import Erdos643Exact.FiveCut

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-five low-degree inequalities starting at n = 106. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

set_option maxHeartbeats 1600000

lemma low5_106 (hn : 106 ≤ X.card) (hr : X.card ≤ 124) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.65*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.2919 := by
    exact five_cut (i := 105) (j := 123) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 2.73973 2.23 0.84 1.22857 0.05622 0.91475 2.136175 1.47202 3.23578 1.81362 1.23808 := by
    constructor <;> norm_num
  have hj : FiveJoint 2.73973 2.23 0.05622 1.22085 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 105) (j₀ := 123) (H := 0.90596) (R := 0.98374) (R' := 0.97581)
    (x₀ := 0.40782) (g := 1.58115) (y₀ := 1) (g₀ := 0) (I := 4.71836) (K := 0.93803)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_125 (hn : 125 ≤ X.card) (hr : X.card ≤ 141) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.61*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.3578 := by
    exact five_cut (i := 124) (j := 140) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 2.97885 2.27 0.86 1.31226 0.0477 0.92301 2.08228 1.49514 3.4814 1.86871 1.23848 := by
    constructor <;> norm_num
  have hj : FiveJoint 2.97885 2.27 0.0477 1.1693 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 124) (j₀ := 140) (H := 0.91701) (R := 0.98572) (R' := 0.97873)
    (x₀ := 0.43617) (g := 1.70979) (y₀ := 1) (g₀ := 0) (I := 4.76099) (K := 0.9451)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_142 (hn : 142 ≤ X.card) (hr : X.card ≤ 150) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.58*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.4013 := by
    exact five_cut (i := 141) (j := 149) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 3.13555 2.29 0.86 1.36923 0.04199 0.93256 2.11362 1.54048 3.6339 1.92215 1.23419 := by
    constructor <;> norm_num
  have hj : FiveJoint 3.13555 2.29 0.04199 1.14415 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 141) (j₀ := 149) (H := 0.92187) (R := 0.98658) (R' := 0.98001)
    (x₀ := 0.4559) (g := 1.80854) (y₀ := 1) (g₀ := 0) (I := 4.78949) (K := 0.9479)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_151 (hn : 151 ≤ X.card) (hr : X.card ≤ 163) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.56*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.54 := by
    exact five_less (j := 162) (by omega) hr hm hd (by norm_num)
  have hs : ScoreTest 3 4.0352 2.33 0.88 1.73184 0.03951 0.9409 2.396165 1.85214 4.52905 2.3304 1.23511 := by
    constructor <;> norm_num
  have hj : FiveJoint 4.0352 2.33 0.03951 1.1052 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 150) (j₀ := 162) (H := 0.92796) (R := 0.98766) (R' := 0.9816)
    (x₀ := 0.57466) (g := 2.53569) (y₀ := 1) (g₀ := 0) (I := 4.80199) (K := 0.95212)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_164 (hn : 164 ≤ X.card) (hr : X.card ≤ 201) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.56*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.545 := by
    exact five_less (j := 200) (by omega) hr hm hd (by norm_num)
  have hs : ScoreTest 3 4.09151 2.35 0.88 1.74106 0.03645 0.94174 2.302305 1.8278 4.58453 2.32199 1.23839 := by
    constructor <;> norm_num
  have hj : FiveJoint 4.09151 2.35 0.03645 1.09099 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 163) (j₀ := 200) (H := 0.94134) (R := 0.99001) (R' := 0.98508)
    (x₀ := 0.57652) (g := 2.51216) (y₀ := 1) (g₀ := 0) (I := 4.81764) (K := 0.96177)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_202 (hn : 202 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.56*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.56 := by
    exact five_all (by omega) hm ((surplus_le (by decide : 5 ≤ 5) (by omega)).trans
      ((div_le_iff₀ (S_pos (show 5 ≤ X.card by omega))).mpr hd.le))
  have hs : ScoreTest 3 4.3428 2.37 0.92 1.8324 0.02986 0.95253 2.35127 1.90637 4.8573 2.42118 1.23368 := by
    constructor <;> norm_num
  have hj : FiveJoint 4.3428 2.37 0.02986 1.06963 := by
    constructor <;> norm_num
  refine low5 (i₀ := 201) (H := 1) (R := 1) (R' := 1)
    (x₀ := 0.59821) (g := 2.50496) (y₀ := 1) (g₀ := 0) (I := 4.85186) (K := 1.00498)
    (by decide) hn hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  · norm_num
  · rw [one_mul,S]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  · linarith
  · norm_num
  · norm_num
  · linarith
  all_goals norm_num [InverseTest,price]

end Weighted
end Furedi.Small
