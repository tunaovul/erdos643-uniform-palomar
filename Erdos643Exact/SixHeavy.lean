module

public import Erdos643Exact.SixRatio

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Large centre degree forces at most one missing star edge. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma finish6_74 (hn : 74 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hm : ((missing X 6 F x).card:ℝ) ≤ 0.07*S X.card 6) :
    (missing X 6 F x).card ≤ 1 := by
  have h : 73 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 73 ≤ X.card-1 by omega)
  apply local_finish (by decide) (by decide) hx hu hf hc _ (by simp; omega)
  apply heavy_test (a := 3) (t := 0.22) (r := 1.42) (by decide) (by omega) hx hu hf hc hi hm
    (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
  norm_num
  linarith only [h]

lemma finish6_146 (hn : 146 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hm : ((missing X 6 F x).card:ℝ) ≤ 0.13*S X.card 6) :
    (missing X 6 F x).card ≤ 1 := by
  have h : 145 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 145 ≤ X.card-1 by omega)
  apply local_finish (by decide) (by decide) hx hu hf hc _ (by simp; omega)
  apply heavy_test (a := 6) (t := 0.32) (r := 1.56) (by decide) (by omega) hx hu hf hc hi hm
    (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
  norm_num
  linarith only [h]

lemma finish6_241 (hn : 241 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hm : ((missing X 6 F x).card:ℝ) ≤ 0.16*S X.card 6) :
    (missing X 6 F x).card ≤ 1 := by
  have h : 240 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 240 ≤ X.card-1 by omega)
  apply local_finish (by decide) (by decide) hx hu hf hc _ (by simp; omega)
  apply heavy_test (a := 9) (t := 0.38) (r := 1.68) (by decide) (by omega) hx hu hf hc hi hm
    (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
  norm_num
  linarith only [h]

lemma finish6_346 (hn : 346 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hm : ((missing X 6 F x).card:ℝ) ≤ 0.25*S X.card 6) :
    (missing X 6 F x).card ≤ 1 := by
  have h : 345 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 345 ≤ X.card-1 by omega)
  apply local_finish (by decide) (by decide) hx hu hf hc _ (by simp; omega)
  apply marked_test (a := 14) (t := 0.42) (r := 1.78) (by decide) (by omega) hx hu hf hc hi _
    (by norm_num) (by norm_num) (by omega) _ (by norm_num)
  · apply mark_limit (a := 14) (r := 4) (b := 0.423) (by decide) (by omega) hx hm
      (by norm_num) (by omega) (by decide) (by decide) (by norm_num) (by linarith)
    norm_num [Nat.choose]
  norm_num
  linarith only [h]

lemma finish6_458 (hn : 458 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hm : ((missing X 6 F x).card:ℝ) ≤ 0.28*S X.card 6) :
    (missing X 6 F x).card ≤ 1 := by
  have h : 457 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 457 ≤ X.card-1 by omega)
  apply local_finish (by decide) (by decide) hx hu hf hc _ (by simp; omega)
  apply marked_test (a := 19) (t := 0.445) (r := 1.85) (by decide) (by omega) hx hu hf hc hi _
    (by norm_num) (by norm_num) (by omega) _ (by norm_num)
  · apply mark_limit (a := 19) (r := 4) (b := 0.4472) (by decide) (by omega) hx hm
      (by norm_num) (by omega) (by decide) (by decide) (by norm_num) (by linarith)
    norm_num [Nat.choose]
  norm_num
  linarith only [h]

end Furedi.Small
