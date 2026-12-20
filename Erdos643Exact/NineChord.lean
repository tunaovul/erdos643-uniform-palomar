module

public import Erdos643Exact.NineSpectral
public import Mathlib.Analysis.Convex.Mul

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A pair of affine lower bounds for the excess on a trace. -/

@[expose] public section

noncomputable section
namespace Furedi.Small

def gain9 (t : ℝ) := 0.95 - (1/9)/(t-0.007) - 2*(1.001-t)^8

lemma gain9_chord9 {a b t m c : ℝ} (ha : 0.007 < a) (hb : b ≤ 1)
    (hab : a < b) (hl : a ≤ t) (hr : t ≤ b) (ga : m*a+c ≤ gain9 a)
    (gb : m*b+c ≤ gain9 b) : m*t+c ≤ gain9 t := by
  let x := (b-t)/(b-a)
  let y := (t-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hr) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hd.le
  have e : x+y=1 := by unfold x y; field_simp; ring
  have f : x*a+y*b=t := by unfold x y; field_simp; ring
  have hp := (convexOn_pow (𝕜 := ℝ) 8).2 (x := 1.001-a) (y := 1.001-b)
    (by rw [Set.mem_Ici]; linarith) (by rw [Set.mem_Ici]; linarith) hx hy e
  simp only [smul_eq_mul] at hp
  rw [show x*(1.001-a)+y*(1.001-b)=1.001-t by linarith only [e,f]] at hp
  have inv : (1/9)/(t-0.007) ≤ x*((1/9)/(a-0.007))+y*((1/9)/(b-0.007)) := by
    have h₁ : 0 < a-0.007 := by linarith
    have h₂ : 0 < b-0.007 := by linarith
    have h₃ : 0 < t-0.007 := by linarith
    unfold x y
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)) hd.le]
  unfold gain9 at *
  linarith only [inv,hp,mul_le_mul_of_nonneg_left ga hx,mul_le_mul_of_nonneg_left gb hy,
    congrArg (fun r => m*r) f,congrArg (fun r => c*r) e,e]

theorem chord9 {t z d : ℝ} (hl : 0.30 ≤ z) (hr : z ≤ 0.78) (hd : 0 ≤ d) (ht : t ≤ 1)
    (h : 0.255 ≤ t → gain9 t ≤ z+d) : t ≤ z-0.045+5*d := by
  rcases lt_or_ge t 0.255 with he|he
  · linarith
  rcases le_or_gt t 0.735 with e|e
  · have g := gain9_chord9 (a := 0.255) (b := 0.735) (m := 1) (c := 0.045)
      (by norm_num) (by norm_num) (by norm_num) he e (by norm_num [gain9]) (by norm_num [gain9])
    linarith only [g,h he,hd]
  · have g := gain9_chord9 (a := 0.735) (b := 1) (m := 0.2) (c := 0.633)
      (by norm_num) (by norm_num) (by norm_num) e.le ht (by norm_num [gain9]) (by norm_num [gain9])
    linarith only [g,h he,hr]

end Furedi.Small
