module

public import Erdos643Exact.MiddlePower

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An affine inequality linking extension and outside degrees. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

namespace Middle
variable {N w u : ℕ} {R D M b t y d e q B C Z I L P : ℝ}

variable {i : ℕ} {l r : ℝ}

structure Band (i : ℕ) (l r C d Z B : ℝ) : Prop where
  pc : 0 < C
  pd : 0 < d
  hz : Z < 1
  pcost : 75 ≤ C*i
  scale : 12 ≤ B*((i:ℝ)-3)
  pb : 0 < B
  slope : C+d ≤ 4
  cut : (C+d)*(1-l+0.0001) < d*Z
  small : B < (4-C-d)*(1-r)
  tangent : 1/(1-Z)+4*Z^2+Z^3 ≤ d+B

lemma Band.line (h : Band i l r C d Z B) (hn : 102 ≤ N)
    (hs : 0 < s) (hS : (N:ℝ)^4 ≤ 24*s)
    (hw : w ≤ N) (hm : (w+1:ℝ)*M ≤ ((N-w:ℕ):ℝ)*N.choose 4)
    (pM : 0 ≤ M) (pe : 0 ≤ e)
    (hB : 12 ≤ B*N)
    (ha : 4*q ≤ 5*e+M+((N-w).choose 4:ℝ)*5+(w:ℝ)*linkCost 5 N (N-w))
    (hq : (1-r)*s ≤ q) (hq' : q ≤ (1-l+0.0001)*s) :
    d*s*((w:ℝ)/N) < d*s-(C+d)*q+5*e := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  let y := 1-(w:ℝ)/N
  have u : ((N-w:ℕ):ℝ) = y*N := by
    rw [Nat.cast_sub hw]
    unfold y
    field_simp
  have v : (w:ℝ) = (1-y)*N := by unfold y; field_simp; ring
  have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_one hp).mpr (Nat.cast_le.mpr hw))
  have hy' : y ≤ 1 := sub_le_self _ (by positivity)
  have pc := h.pc
  have pd := h.pd
  suffices (C+d)*q < d*y*s+5*e by unfold y at this; linarith only [this]
  rcases le_or_gt y Z with g|g
  · have a := mixed_scaled hn hS u v hy (g.trans_lt h.hz) hm pM
    have b := pure_scaled hS u
    have c := link_scaled hn _ _ hS u v hy hy' hB
    have f := cost_line h.hz hy g h.tangent
    have k : B*s < (4-C-d)*q := by
      apply (mul_lt_mul_of_pos_right h.small hs).trans_le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hq (by linarith only [h.slope])
    linarith only [ha,a,b,c,k,mul_le_mul_of_nonneg_right f hs.le]
  linarith only [pe,mul_le_mul_of_nonneg_left hq' (add_pos pc pd).le,
    mul_lt_mul_of_pos_right h.cut hs,mul_lt_mul_of_pos_right g (mul_pos pd hs)]

end Middle
end Furedi.Small
