module

public import Erdos643Exact.PureOne
public import Mathlib.Analysis.Convex.Mul

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Chords for the two rank-eight size ranges. -/

@[expose] public section

noncomputable section
namespace Furedi.Small

def gain8 (u v w t : ℝ) := u - (1/8)/(t-v) - (w-t)^7

lemma gain8_chord {u v w a b t m c : ℝ} (ha : v < a) (hb : b ≤ w)
    (hab : a < b) (hl : a ≤ t) (hr : t ≤ b) (ga : m*a+c ≤ gain8 u v w a)
    (gb : m*b+c ≤ gain8 u v w b) : m*t+c ≤ gain8 u v w t := by
  let x := (b-t)/(b-a)
  let y := (t-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hr) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hd.le
  have e : x+y=1 := by unfold x y; field_simp; ring
  have f : x*a+y*b=t := by unfold x y; field_simp; ring
  have hp := (convexOn_pow (𝕜 := ℝ) 7).2 (x := w-a) (y := w-b)
    (by rw [Set.mem_Ici]; linarith) (by rw [Set.mem_Ici]; linarith) hx hy e
  simp only [smul_eq_mul] at hp
  rw [show x*(w-a)+y*(w-b)=w-t by linarith only [congrArg (fun r => w*r) e,f]] at hp
  have inv : (1/8)/(t-v) ≤ x*((1/8)/(a-v))+y*((1/8)/(b-v)) := by
    have h₁ : 0 < a-v := by linarith
    have h₂ : 0 < b-v := by linarith
    have h₃ : 0 < t-v := by linarith
    unfold x y
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)) hd.le]
  unfold gain8 at *
  linarith only [inv,hp,mul_le_mul_of_nonneg_left ga hx,mul_le_mul_of_nonneg_left gb hy,
    congrArg (fun r => m*r) f,congrArg (fun r => c*r) e,congrArg (fun r => u*r) e]


variable {t z d : ℝ}

lemma early_chord (hd : 0 ≤ d) (ht : t ≤ 1)
    (h : 0.23 ≤ t → gain8 0.918 0.014 1.002 t ≤ 0.16+d) :
    t ≤ 0.23+1.25*d := by
  rcases lt_or_ge t 0.23 with he|he
  · linarith
  have g := gain8_chord (u := 0.918) (v := 0.014) (w := 1.002)
    (a := 0.23) (b := 1) (m := 0.8) (c := -0.024)
    (by norm_num) (by norm_num) (by norm_num) he ht (by norm_num [gain8]) (by norm_num [gain8])
  linarith only [g,h he]

lemma late_chord (hd : 0 ≤ d) (ht : t ≤ 1)
    (h : 0.23 ≤ t → gain8 0.967 0.006 1.001 t ≤ 0.295+d) :
    t ≤ 0.244+1.5*d := by
  rcases lt_or_ge t 0.244 with he|he
  · linarith
  have g := gain8_chord (u := 0.967) (v := 0.006) (w := 1.001)
    (a := 0.244) (b := 1) (m := 2/3) (c := 0.295-(2/3)*0.244)
    (by norm_num) (by norm_num) (by norm_num) he ht (by norm_num [gain8]) (by norm_num [gain8])
  linarith only [g,h (by linarith)]

lemma middle_chord (hl : 0.295 ≤ z) (hr : z ≤ 0.75) (hd : 0 ≤ d) (ht : t ≤ 1)
    (h : 0.23 ≤ t → gain8 0.967 0.006 1.001 t ≤ z+d) :
    t ≤ z-0.026+10/3*d := by
  rcases lt_or_ge t 0.269 with he|he
  · linarith
  rcases le_or_gt t 0.724 with e|e
  · have g := gain8_chord (u := 0.967) (v := 0.006) (w := 1.001)
      (a := 0.269) (b := 0.724) (m := 1) (c := 0.026)
      (by norm_num) (by norm_num) (by norm_num) he e (by norm_num [gain8]) (by norm_num [gain8])
    linarith only [g,h (by linarith),hd]
  · have g := gain8_chord (u := 0.967) (v := 0.006) (w := 1.001)
      (a := 0.724) (b := 1) (m := 0.3) (c := 0.5328)
      (by norm_num) (by norm_num) (by norm_num) e.le ht (by norm_num [gain8]) (by norm_num [gain8])
    linarith only [g,h (by linarith),hr]

end Furedi.Small
