module

public import Erdos643Exact.SevenRatio

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Four applications of the heavy-point bound. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma seven_finish (hn : 86 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hm : ((missing X 7 F x).card:ℝ) ≤ 0.036*S X.card 7 ∨
      (((missing X 7 F x).card:ℝ) ≤ 0.065*S X.card 7 ∧ 151 ≤ X.card) ∨
      (((missing X 7 F x).card:ℝ) ≤ 0.15*S X.card 7 ∧ 251 ≤ X.card) ∨
      (((missing X 7 F x).card:ℝ) ≤ 0.24*S X.card 7 ∧ 521 ≤ X.card)) :
    (missing X 7 F x).card ≤ 1 := by
  apply local_finish (by decide) (by decide) hx hu hf hc _ (by simp; omega)
  rcases hm with hm|⟨hm,h⟩|⟨hm,h⟩|⟨hm,h⟩
  · apply heavy_test (a := 2) (t := 0.15) (r := 1.3) (by decide) (by omega) hx hu hf hc hi hm
      (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
    norm_num
    linarith only [show 85 ≤ ((X.card-1:ℕ):ℝ) by exact_mod_cast (show 85 ≤ X.card-1 by omega)]
  · apply heavy_test (a := 4) (t := 0.18) (r := 1.3) (by decide) (by omega) hx hu hf hc hi hm
      (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
    norm_num
    linarith only [show 150 ≤ ((X.card-1:ℕ):ℝ) by exact_mod_cast (show 150 ≤ X.card-1 by omega)]
  · apply heavy_test (a := 7) (t := 0.35) (r := 1.6) (by decide) (by omega) hx hu hf hc hi hm
      (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
    norm_num
    linarith only [show 250 ≤ ((X.card-1:ℕ):ℝ) by exact_mod_cast (show 250 ≤ X.card-1 by omega)]
  · apply heavy_test (a := 14) (t := 0.52) (r := 2.15) (by decide) (by omega) hx hu hf hc hi hm
      (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
    norm_num
    linarith only [show 520 ≤ ((X.card-1:ℕ):ℝ) by exact_mod_cast (show 520 ≤ X.card-1 by omega)]

end Furedi.Small
