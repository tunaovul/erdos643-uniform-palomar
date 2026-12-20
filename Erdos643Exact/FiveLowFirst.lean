module

public import Erdos643Exact.FiveCut

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-five low-degree inequalities starting at n = 53. -/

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

lemma low5_53 (hn : 53 ≤ X.card) (hr : X.card ≤ 60) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.0857 := by
    refine five_all (by omega) hm (five_cross (i := 52) (j := 59) (by omega) hn hr
      (by decide) (by decide) hx hu hf hc hi hm hd.le ?_ ?_ ?_).le
    all_goals norm_num
  have hs : ScoreTest 3 2.54407 2.39 0.8 1.06446 0.05865 0.91089 2.052905 1.35949 3.0187 1.6854 1.27249 := by
    constructor <;> norm_num
  have hj : FiveJoint 2.54407 2.39 0.05865 1.23151 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 52) (j₀ := 59) (H := 0.81161) (R := 0.96611) (R' := 0.95001)
    (x₀ := 0.35093) (g := 1.46093) (y₀ := 0.52607) (g₀ := 2.53188) (I := 4.43971) (K := 0.8739)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_61 (hn : 61 ≤ X.card) (hr : X.card ≤ 67) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.1192 := by
    refine five_all (by omega) hm (five_cross (i := 60) (j := 66) (by omega) hn hr
      (by decide) (by decide) hx hu hf hc hi hm hd.le ?_ ?_ ?_).le
    all_goals norm_num
  have hs : ScoreTest 3 2.85198 2.67 0.82 1.06815 0.0652 0.90674 2.151475 1.40269 3.33082 1.78581 1.33282 := by
    constructor <;> norm_num
  have hj : FiveJoint 2.85198 2.67 0.0652 1.2055 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 60) (j₀ := 66) (H := 0.83021) (R := 0.9697) (R' := 0.95523)
    (x₀ := 0.35378) (g := 1.44217) (y₀ := 0.67234) (g₀ := 3.6209) (I := 4.51249) (K := 0.88615)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_68 (hn : 68 ≤ X.card) (hr : X.card ≤ 72) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.1386 := by
    refine five_all (by omega) hm (five_cross (i := 67) (j := 71) (by omega) hn hr
      (by decide) (by decide) hx hu hf hc hi hm hd.le ?_ ?_ ?_).le
    all_goals norm_num
  have hs : ScoreTest 3 3.1417 2.83 0.82 1.0642 0.07115 0.9039 2.246525 1.44197 3.61324 1.87703 1.36879 := by
    constructor <;> norm_num
  have hj : FiveJoint 3.1417 2.83 0.07115 1.19206 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 67) (j₀ := 71) (H := 0.8414) (R := 0.97184) (R' := 0.95834)
    (x₀ := 0.3537) (g := 1.42259) (y₀ := 0.81746) (g₀ := 4.73958) (I := 4.56226) (K := 0.8933)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_73 (hn : 73 ≤ X.card) (hr : X.card ≤ 74) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.1392 := by
    refine five_all (by omega) hm (five_cross (i := 72) (j := 73) (by omega) hn hr
      (by decide) (by decide) hx hu hf hc hi hm hd.le ?_ ?_ ?_).le
    all_goals norm_num
  have hs : ScoreTest 3 2.74592 2.63 0.82 1.04407 0.06266 0.90447 2.040705 1.34338 3.22789 1.72047 1.32651 := by
    constructor <;> norm_num
  have hj : FiveJoint 2.74592 2.63 0.06266 1.20824 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 72) (j₀ := 73) (H := 0.84548) (R := 0.97261) (R' := 0.95946)
    (x₀ := 0.34806) (g := 1.38864) (y₀ := 0.77307) (g₀ := 4.37399) (I := 4.59201) (K := 0.89552)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

lemma low5_75 (hn : 75 ≤ X.card) (hr : X.card ≤ 76) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < 0.30*S X.card 5) : False := by
  have hl : ∀ w ∈ X, surplus X.card 5 F w ≤ 0.1508 := by
    refine five_all (by omega) hm (five_cross (i := 74) (j := 75) (by omega) hn hr
      (by decide) (by decide) hx hu hf hc hi hm hd.le ?_ ?_ ?_).le
    all_goals norm_num
  have hs : ScoreTest 3 3.26659 2.85 0.82 1.05494 0.07425 0.89948 2.240345 1.43405 3.73544 1.90114 1.3768 := by
    constructor <;> norm_num
  have hj : FiveJoint 3.26659 2.85 0.07425 1.19142 := by
    constructor <;> norm_num
  refine five_interval (i₀ := 74) (j₀ := 75) (H := 0.84935) (R := 0.97334) (R' := 0.96053)
    (x₀ := 0.35173) (g := 1.39981) (y₀ := 0.94073) (g₀ := 5.53213) (I := 4.60281) (K := 0.89818)
    (by decide) hn hr hu hf hc hi hl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs hj ?_ ?_ ?_ ?_
  all_goals norm_num [InverseTest,price]

end Weighted
end Furedi.Small
