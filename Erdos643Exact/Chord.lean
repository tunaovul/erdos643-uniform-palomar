module

public import Erdos643Exact.Continuation
public import Mathlib.Analysis.Convex.Mul

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A pair of affine lower bounds for the excess on a trace. -/

@[expose] public section

noncomputable section
namespace Furedi.Small

def gain (t : ℝ) := 0.96 - 0.1/(t-0.004) - 2*(1.001-t)^9

lemma gain_chord {a b t m c : ℝ} (ha : 0.004 < a) (hb : b ≤ 1)
    (hab : a < b) (hl : a ≤ t) (hr : t ≤ b) (ga : m*a+c ≤ gain a)
    (gb : m*b+c ≤ gain b) : m*t+c ≤ gain t := by
  let x := (b-t)/(b-a)
  let y := (t-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hr) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hd.le
  have e : x+y=1 := by unfold x y; field_simp; ring
  have f : x*a+y*b=t := by unfold x y; field_simp; ring
  have hp := (convexOn_pow (𝕜 := ℝ) 9).2 (x := 1.001-a) (y := 1.001-b)
    (by rw [Set.mem_Ici]; linarith) (by rw [Set.mem_Ici]; linarith) hx hy e
  simp only [smul_eq_mul] at hp
  rw [show x*(1.001-a)+y*(1.001-b)=1.001-t by linarith only [e,f]] at hp
  have inv : 0.1/(t-0.004) ≤ x*(0.1/(a-0.004))+y*(0.1/(b-0.004)) := by
    have h₁ : 0 < a-0.004 := by linarith
    have h₂ : 0 < b-0.004 := by linarith
    have h₃ : 0 < t-0.004 := by linarith
    unfold x y
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)) hd.le]
  unfold gain at *
  linarith only [inv,hp,mul_le_mul_of_nonneg_left ga hx,mul_le_mul_of_nonneg_left gb hy,
    congrArg (fun r => m*r) f,congrArg (fun r => c*r) e,e]

theorem chord {t z d : ℝ} (hl : 0.24 ≤ z) (hr : z ≤ 0.8) (hd : 0 ≤ d) (ht : t ≤ 1)
    (h : 0.215 ≤ t → gain t ≤ z+d) : t ≤ z-0.025+4*d := by
  rcases lt_or_ge t 0.215 with he|he
  · linarith
  rcases le_or_gt t 0.775 with e|e
  · have g := gain_chord (a := 0.215) (b := 0.775) (m := 1) (c := 0.025)
      (by norm_num) (by norm_num) (by norm_num) he e (by norm_num [gain]) (by norm_num [gain])
    linarith only [g,h he,hd]
  · have g := gain_chord (a := 0.775) (b := 1) (m := 0.25) (c := 0.60625)
      (by norm_num) (by norm_num) (by norm_num) e.le ht (by norm_num [gain]) (by norm_num [gain])
    linarith only [g,h he,hr]

end Furedi.Small
