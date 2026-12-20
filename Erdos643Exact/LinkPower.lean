module

public import Erdos643Exact.MiddleScale

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! At N≥102 the common-point estimate dominates the two-step estimate
after passing to powers. -/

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

lemma cubic_link (hn : 102 ≤ (N:ℝ)) (u : ℕ) :
    192*(u:ℝ)^2+384*N ≤ 4*(u:ℝ)^3+12*(N:ℝ)^2 := by
  have a : 0 ≤ ((u:ℝ)-32)^2*((u:ℝ)+16) := by positivity
  linarith only [a,hn,sq_nonneg ((N:ℝ)-102)]

lemma link_power (hn : 102 ≤ N) (u : ℕ) :
    24*(linkCost 5 N u:ℝ) ≤ 4*(u:ℝ)^3+12*(N:ℝ)^2 := by
  have a := choose_estimate u 3
  have b := choose_estimate N 2
  have c := choose_estimate u 2
  norm_num [Nat.factorial] at a b c
  unfold linkCost
  rw [Nat.cast_max]
  norm_num
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 24)]
  apply max_le
  · linarith only [a,b]
  · linarith only [c,cubic_link (by exact_mod_cast hn : 102 ≤ (N:ℝ)) u]

lemma link_scaled (hn : 102 ≤ N) (u w : ℕ)
    (hS : (N:ℝ)^4 ≤ 24*s)
    (hu : (u:ℝ) = y*N) (hw : (w:ℝ) = (1-y)*N)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hB : 12 ≤ B*N) :
    ((w:ℝ)*linkCost 5 N u) ≤ (1-y)*(4*y^3+B)*s := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h : 24*(linkCost 5 N u:ℝ) ≤ (4*y^3+B)*N^3 := by
    have h := link_power hn u
    rw [hu] at h
    linarith only [h,mul_le_mul_of_nonneg_right hB (sq_nonneg (N:ℝ))]
  have pB : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith) hp
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) w)
  rw [hw] at h' ⊢
  have e := sub_nonneg.mpr hy'
  linarith only [h',mul_le_mul_of_nonneg_left hS (show 0 ≤ (1-y)*(4*y^3+B) by positivity)]

end Middle
end Furedi.Small
