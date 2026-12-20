module

public import Erdos643Exact.SixRoots

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Four-set and triple densities and the resulting weighted contradictions. -/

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

lemma low6_119 (hn : 119 ≤ X.card) (hr : X.card ≤ 119)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.001) : False := by
  refine low6 (i := 118) (H := 0.8417) (x₀ := 0.243) (g := 1.18) (y₀ := 0.244) (h₀ := 1.18)
    (p := 0.2543) (A := 915) (B := 957) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root119 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 118) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_120 (hn : 120 ≤ X.card) (hr : X.card ≤ 124)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.007) : False := by
  refine low6 (i := 119) (H := 0.8477) (x₀ := 0.246) (g := 1.18) (y₀ := 0.252) (h₀ := 1.21)
    (p := 0.2625) (A := 917) (B := 958) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root120 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 123) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_125 (hn : 125 ≤ X.card) (hr : X.card ≤ 140)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.026) : False := by
  refine low6 (i := 124) (H := 0.8642) (x₀ := 0.253) (g := 1.19) (y₀ := 0.276) (h₀ := 1.32)
    (p := 0.287) (A := 921) (B := 960) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root125 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 139) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_141 (hn : 141 ≤ X.card) (hr : X.card ≤ 177)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.065) : False := by
  refine low6 (i := 140) (H := 0.8915) (x₀ := 0.264) (g := 1.22) (y₀ := 0.335) (h₀ := 1.62)
    (p := 0.3469) (A := 929) (B := 964) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root141 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 176) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_178 (hn : 178 ≤ X.card) (hr : X.card ≤ 241)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.122) : False := by
  refine low6 (i := 177) (H := 0.9194) (x₀ := 0.277) (g := 1.24) (y₀ := 0.465) (h₀ := 2.46)
    (p := 0.4792) (A := 942) (B := 971) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root178 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 240) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_242 (hn : 242 ≤ X.card) (hr : X.card ≤ 302)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.17) : False := by
  refine low6 (i := 241) (H := 0.9353) (x₀ := 0.284) (g := 1.26) (y₀ := 0.726) (h₀ := 4.54)
    (p := 0.7451) (A := 958) (B := 979) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root242 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 301) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_303 (hn : 303 ≤ X.card) (hr : X.card ≤ 332)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.19) : False := by
  refine low6 (i := 302) (H := 0.9411) (x₀ := 0.285) (g := 1.26) (y₀ := 1) (h₀ := 0)
    (p := 1) (A := 966) (B := 983) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root303 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 331) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_333 (hn : 333 ≤ X.card) (hr : X.card ≤ 401)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.272) : False := by
  refine low6 (i := 332) (H := 0.951) (x₀ := 0.313) (g := 1.4) (y₀ := 1) (h₀ := 0)
    (p := 1) (A := 968) (B := 984) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root333 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 400) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_402 (hn : 402 ≤ X.card) (hr : X.card ≤ 457)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.36) : False := by
  refine low6 (i := 401) (H := 0.957) (x₀ := 0.346) (g := 1.57) (y₀ := 1) (h₀ := 0)
    (p := 1) (A := 974) (B := 987) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root402 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · exact six_H (j := 456) (by omega) hr (by decide) (by norm_num)
  all_goals norm_num [InverseTest,price]

lemma low6_458 (hn : 458 ≤ X.card)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ 0.37) : False := by
  refine low6 (i := 457) (H := 1) (x₀ := 0.358) (g := 1.58) (y₀ := 1) (h₀ := 0)
    (p := 1) (A := 978) (B := 989) (by decide) hn hu hf hc hi hl (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ six_root458 ?_ ?_ (by decide) (by decide) (by decide) ?_
  · rw [one_mul]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  all_goals norm_num [InverseTest,price]

end Weighted
end Furedi.Small
