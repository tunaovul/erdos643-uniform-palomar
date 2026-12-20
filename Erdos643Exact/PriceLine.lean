module

public import Erdos643Exact.GainExact

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Chords for the cost of the extensions of a fixed trace. -/

@[expose] public section

noncomputable section
namespace Furedi.Small
variable {k : ℕ} {u H a b t m c d z g : ℝ}

def Gain (k : ℕ) (u H t z : ℝ) : Prop :=
  t ≤ 1 ∧ (0 < t → u-H*price k t ≤ z)

lemma price_line (hk : 1 ≤ k) (hH : 0 ≤ H) (ha : 0 < a) (hb : b ≤ 1)
    (hab : a < b) (hl : a ≤ t) (hr : t ≤ b)
    (ga : m*a+c ≤ u-H*price k a) (gb : m*b+c ≤ u-H*price k b)
    (h : Gain k u H t z) : m*t+c ≤ z := by
  let x := (b-t)/(b-a)
  let y := (t-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hr) hd.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hd.le
  have e : x+y=1 := by unfold x y; field_simp; ring
  have f : x*a+y*b=t := by unfold x y; field_simp; ring
  have hp := (convexOn_pow (𝕜 := ℝ) (k-1)).2 (x := 1-a) (y := 1-b)
    (by rw [Set.mem_Ici]; linarith) (by rw [Set.mem_Ici]; linarith) hx hy e
  simp only [smul_eq_mul] at hp
  rw [show x*(1-a)+y*(1-b)=1-t by linarith only [e,f]] at hp
  have hi : 1/t ≤ x*(1/a)+y*(1/b) := by
    have h₂ : 0 < b := ha.trans hab
    have h₃ := ha.trans_le hl
    unfold x y
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)) hd.le]
  have h' := h.2 (ha.trans_le hl)
  unfold price at ga gb h'
  have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ H/k by positivity)
  simp only [div_eq_mul_inv] at hi' ga gb h'
  linarith only [hi',h',mul_le_mul_of_nonneg_left hp hH,mul_le_mul_of_nonneg_left ga hx,
    mul_le_mul_of_nonneg_left gb hy,congrArg (fun r => m*r) f,
    congrArg (fun r => c*r) e,congrArg (fun r => u*r) e]

lemma gain_cap (hk : 1 ≤ k) (hH : 0 ≤ H) (ha : 0 < a) (hb : a < 1)
    (hd : 0 ≤ d) (hg : 0 < g)
    (ga : z ≤ u-H*price k a) (gb : 1-a ≤ g*(u-H*price k 1-z))
    (h : Gain k u H t (z+d)) : t ≤ a+g*d := by
  rcases le_or_gt t a with e|e
  · exact e.trans (le_add_of_nonneg_right (by positivity))
  have he := price_line (m := 1/g) (c := z-1/g*a) hk hH ha le_rfl hb e.le h.1
    (by linarith only [ga]) (by field_simp; linarith only [gb]) h
  field_simp at he
  linarith only [he]

end Furedi.Small
