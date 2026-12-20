module

public import Erdos643Exact.FiveLowFirst

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-five low-degree inequalities starting at n = 77. -/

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

lemma low5_77 (hn : 77 ≤ X.card) (hr : X.card ≤ 77) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.1529 := by
    exact five_cut (i := 76) (j := 76) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 3.23485 2.83 0.82 1.05118 0.07358 0.90044 2.2388 1.43207 3.70436 1.89201 1.37174 := by
    constructor <;> norm_num
  have hj : FiveJoint 3.23485 2.83 0.07358 1.1929 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 76) (j₀ := 76) (H := 0.85122) (R := 0.97369) (R' := 0.96104)
    (x₀ := 0.35077) (g := 1.39222) (y₀ := 0.95713) (g₀ := 5.61885) (I := 4.61305) (K := 0.8993)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_78 (hn : 78 ≤ X.card) (hr : X.card ≤ 78) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.1547 := by
    exact five_cut (i := 77) (j := 77) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 3.27828 2.87 0.82 1.05166 0.07468 0.89886 2.23849 1.43167 3.74689 1.90237 1.38158 := by
    constructor <;> norm_num
  have hj : FiveJoint 3.27828 2.87 0.07468 1.19564 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 77) (j₀ := 77) (H := 0.85303) (R := 0.97403) (R' := 0.96154)
    (x₀ := 0.35096) (g := 1.3901) (y₀ := 0.98385) (g₀ := 5.76417) (I := 4.61797) (K := 0.90055)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_79 (hn : 79 ≤ X.card) (hr : X.card ≤ 82) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.1674 := by
    exact five_cut (i := 78) (j := 81) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 3.29754 2.83 0.82 1.07333 0.07503 0.89836 2.24915 1.44534 3.76576 1.91772 1.37353 := by
    constructor <;> norm_num
  have hj : FiveJoint 3.29754 2.83 0.07503 1.19297 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 78) (j₀ := 81) (H := 0.85989) (R := 0.97531) (R' := 0.96342)
    (x₀ := 0.35756) (g := 1.41043) (y₀ := 1) (g₀ := 0) (I := 4.62278) (K := 0.90569)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_83 (hn : 83 ≤ X.card) (hr : X.card ≤ 98) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.2205 := by
    exact five_cut (i := 82) (j := 97) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 3.14909 2.71 0.84 1.16202 0.07167 0.90316 2.295175 1.5051 3.63373 1.93275 1.34421 := by
    constructor <;> norm_num
  have hj : FiveJoint 3.14909 2.71 0.07167 1.20156 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 82) (j₀ := 97) (H := 0.88192) (R := 0.97939) (R' := 0.96939)
    (x₀ := 0.38497) (g := 1.50745) (y₀ := 1) (g₀ := 0) (I := 4.64083) (K := 0.92207)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_99 (hn : 99 ≤ X.card) (hr : X.card ≤ 105) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.2207 := by
    exact five_cut (i := 98) (j := 104) (by decide) hn hr hx hu hf hc hi hm hd
      (by norm_num) (by norm_num)
  have hs : ScoreTest 3 2.60337 2.33 0.82 1.11732 0.06005 0.90865 2.078635 1.39379 3.09002 1.72983 1.26273 := by
    constructor <;> norm_num
  have hj : FiveJoint 2.60337 2.33 0.06005 1.2376 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 98) (j₀ := 104) (H := 0.88952) (R := 0.98077) (R' := 0.97143)
    (x₀ := 0.37226) (g := 1.43277) (y₀ := 1) (g₀ := 0) (I := 4.69856) (K := 0.92607)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

end Weighted
end Furedi.Small
