module

public import Erdos643Exact.SevenDensity

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Six affine comparisons in the gain calculation. -/

@[expose] public section

noncomputable section
namespace Furedi.Small
variable {n : ℕ} {t z : ℝ}

lemma line7_0 (hn : 251 ≤ n) (h : GainLimit n t z) (ha : 0.28 ≤ t) :
    (0)*t+(0.133) ≤ z := by
  have h₁ : 251 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := gain7_chord (u := 0.856) (v := 0.028) (w := 1.004)
    (a := 0.28) (b := 1) (m := 0) (c := 0.133)
    (by norm_num) (by norm_num) (by norm_num) ha h.1 (by norm_num [gain7]) (by norm_num [gain7])
  apply g.trans
  apply h.2 (by linarith)
  · rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    linarith only [h₁]
  · linarith only [h₁]
  · norm_num
  linarith only [h₁]

lemma line7_1 (hn : 321 ≤ n) (h : GainLimit n t z) (ha : 0.35 ≤ t) :
    (0)*t+(0.361) ≤ z := by
  have h₁ : 321 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := gain7_chord (u := 0.887) (v := 0.022) (w := 1.004)
    (a := 0.35) (b := 1) (m := 0) (c := 0.361)
    (by norm_num) (by norm_num) (by norm_num) ha h.1 (by norm_num [gain7]) (by norm_num [gain7])
  apply g.trans
  apply h.2 (by linarith)
  · rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    linarith only [h₁]
  · linarith only [h₁]
  · norm_num
  linarith only [h₁]

lemma line7_2 (hn : 521 ≤ n) (h : GainLimit n t z) (ha : 0.26 ≤ t) :
    (10/13)*t+(0.17-(10/13)*0.26) ≤ z := by
  have h₁ : 521 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := gain7_chord (u := 0.93) (v := 0.014) (w := 1.002)
    (a := 0.26) (b := 1) (m := 10/13) (c := 0.17-(10/13)*0.26)
    (by norm_num) (by norm_num) (by norm_num) ha h.1 (by norm_num [gain7]) (by norm_num [gain7])
  apply g.trans
  apply h.2 (by linarith)
  · rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    linarith only [h₁]
  · linarith only [h₁]
  · norm_num
  linarith only [h₁]

lemma line7_3 (hn : 1101 ≤ n) (h : GainLimit n t z) (ha : 0.31 ≤ t) :
    (0.5)*t+(0.205) ≤ z := by
  have h₁ : 1101 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := gain7_chord (u := 0.967) (v := 0.007) (w := 1.001)
    (a := 0.31) (b := 1) (m := 0.5) (c := 0.205)
    (by norm_num) (by norm_num) (by norm_num) ha h.1 (by norm_num [gain7]) (by norm_num [gain7])
  apply g.trans
  apply h.2 (by linarith)
  · rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    linarith only [h₁]
  · linarith only [h₁]
  · norm_num
  linarith only [h₁]

lemma line7_4 (hn : 1101 ≤ n) (h : GainLimit n t z) (ha : 0.32 ≤ t) (hb : t ≤ 0.72) :
    (1)*t+(0.04) ≤ z := by
  have h₁ : 1101 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := gain7_chord (u := 0.967) (v := 0.007) (w := 1.001)
    (a := 0.32) (b := 0.72) (m := 1) (c := 0.04)
    (by norm_num) (by norm_num) (by norm_num) ha hb (by norm_num [gain7]) (by norm_num [gain7])
  apply g.trans
  apply h.2 (by linarith)
  · rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    linarith only [h₁]
  · linarith only [h₁]
  · norm_num
  linarith only [h₁]

lemma line7_5 (hn : 1101 ≤ n) (h : GainLimit n t z) (ha : 0.72 ≤ t) :
    (0.2)*t+(0.616) ≤ z := by
  have h₁ : 1101 ≤ (n:ℝ) := by exact_mod_cast hn
  have g := gain7_chord (u := 0.967) (v := 0.007) (w := 1.001)
    (a := 0.72) (b := 1) (m := 0.2) (c := 0.616)
    (by norm_num) (by norm_num) (by norm_num) ha h.1 (by norm_num [gain7]) (by norm_num [gain7])
  apply g.trans
  apply h.2 (by linarith)
  · rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    linarith only [h₁]
  · linarith only [h₁]
  · norm_num
  linarith only [h₁]

end Furedi.Small
