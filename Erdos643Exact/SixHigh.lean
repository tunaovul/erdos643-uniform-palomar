module

public import Erdos643Exact.SixHeavy

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! At finite sizes, a degree above 45 percent implies the near-star bounds. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma six_high (hn : 74 ≤ X.card) (hr : X.card ≤ 457) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hd : 0.45*S X.card 6 ≤ degree F x) :
    (missing X 6 F x).card ≤ 1 := by
  have hs := S_pos (show 6 ≤ X.card by omega)
  have p := six_P (show 6 ≤ X.card by omega)
  rcases le_or_gt X.card 145 with h0|h0
  · apply finish6_74 (by omega) hx hu hf hc hi
    apply union_drop (r := 139/2772) (d := 0.64) (by decide) (by omega)
      hx hu hf hc _ (by norm_num) _ hd (by norm_num) (by norm_num)
    · have g := six_SD (a := 74) (b := 100) (c := 64) (by decide)
        (by omega : 74 ≤ X.card) (by decide +kernel)
      norm_num at g
      linarith only [g]
    linarith only [p,mul_le_mul_of_nonneg_right
      (show (X.card:ℝ) ≤ 145 by exact_mod_cast (show X.card ≤ 145 by omega)) hs.le]
  rcases le_or_gt X.card 240 with h1|h1
  · apply finish6_146 (by omega) hx hu hf hc hi
    apply union_drop (r := 234/2772) (d := 0.8) (by decide) (by omega)
      hx hu hf hc _ (by norm_num) _ hd (by norm_num) (by norm_num)
    · have g := six_SD (a := 146) (b := 100) (c := 80) (by decide)
        (by omega : 146 ≤ X.card) (by decide +kernel)
      norm_num at g
      linarith only [g]
    linarith only [p,mul_le_mul_of_nonneg_right
      (show (X.card:ℝ) ≤ 240 by exact_mod_cast (show X.card ≤ 240 by omega)) hs.le]
  rcases le_or_gt X.card 345 with h2|h2
  · apply finish6_241 (by omega) hx hu hf hc hi
    apply union_drop (r := 339/2772) (d := 0.87) (by decide) (by omega)
      hx hu hf hc _ (by norm_num) _ hd (by norm_num) (by norm_num)
    · have g := six_SD (a := 241) (b := 100) (c := 87) (by decide)
        (by omega : 241 ≤ X.card) (by decide +kernel)
      norm_num at g
      linarith only [g]
    linarith only [p,mul_le_mul_of_nonneg_right
      (show (X.card:ℝ) ≤ 345 by exact_mod_cast (show X.card ≤ 345 by omega)) hs.le]
  · apply finish6_346 (by omega) hx hu hf hc hi
    apply union_drop (r := 451/2772) (d := 0.91) (by decide) (by omega)
      hx hu hf hc _ (by norm_num) _ hd (by norm_num) (by norm_num)
    · have g := six_SD (a := 346) (b := 100) (c := 91) (by decide)
        (by omega : 346 ≤ X.card) (by decide +kernel)
      norm_num at g
      linarith only [g]
    linarith only [p,mul_le_mul_of_nonneg_right
      (show (X.card:ℝ) ≤ 457 by exact_mod_cast (show X.card ≤ 457 by omega)) hs.le]

end Furedi.Small
