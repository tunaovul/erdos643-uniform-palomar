module

public import Erdos643Exact.SevenCross
public import Mathlib.Analysis.Convex.Mul

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Chords for the rank-seven size ranges. -/

@[expose] public section

noncomputable section
namespace Furedi.Small

def gain7 (u v w t : ℝ) := u - (1/7)/(t-v) - (w-t)^6

lemma gain7_chord {u v w a b t m c : ℝ} (ha : v < a) (hb : b ≤ w)
    (hab : a < b) (hl : a ≤ t) (hr : t ≤ b) (ga : m*a+c ≤ gain7 u v w a)
    (gb : m*b+c ≤ gain7 u v w b) : m*t+c ≤ gain7 u v w t := by
  let x := (b-t)/(b-a)
  let y := (t-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hr) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hd.le
  have e : x+y=1 := by unfold x y; field_simp; ring
  have f : x*a+y*b=t := by unfold x y; field_simp; ring
  have hp := (convexOn_pow (𝕜 := ℝ) 6).2 (x := w-a) (y := w-b)
    (by rw [Set.mem_Ici]; linarith) (by rw [Set.mem_Ici]; linarith) hx hy e
  simp only [smul_eq_mul] at hp
  rw [show x*(w-a)+y*(w-b)=w-t by linarith only [congrArg (fun r => w*r) e,f]] at hp
  have inv : (1/7)/(t-v) ≤ x*((1/7)/(a-v))+y*((1/7)/(b-v)) := by
    have h₁ : 0 < a-v := by linarith
    have h₂ : 0 < b-v := by linarith
    have h₃ : 0 < t-v := by linarith
    unfold x y
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)) hd.le]
  unfold gain7 at *
  linarith only [inv,hp,mul_le_mul_of_nonneg_left ga hx,mul_le_mul_of_nonneg_left gb hy,
    congrArg (fun r => m*r) f,congrArg (fun r => c*r) e,congrArg (fun r => u*r) e]


variable {t z d : ℝ}

end Furedi.Small
