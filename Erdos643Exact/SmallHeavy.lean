module

public import Erdos643Exact.EightBase
public import Erdos643Exact.ExceptionalDegree

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A sufficient criterion for the absence of heavy points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local
variable {p v u d w m a : ℕ} {t r M : ℝ}

lemma choose_ratio (hp : 1 ≤ p) (hv : 0 < v) (hu : u ≤ v)
    (ht : (u:ℝ) ≤ t*v) :
    (v:ℝ)*u.choose p ≤ t^(p-1)*u*(v.choose p:ℝ) := by
  have h : (0:ℝ) < v := by exact_mod_cast hv
  have h' := (div_le_iff₀ h).mpr ht
  apply le_trans (mul_le_mul_of_nonneg_left (fraction_choose hu hv) h.le)
  rw [← mul_assoc,← Nat.sub_add_cancel hp,pow_succ]
  rw [mul_left_comm (v:ℝ), mul_div_cancel₀ _ h.ne', Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

lemma heavy_arith (hk : 3 ≤ k) (hv : k ≤ v) (hu : u ≤ v)
    (h₁ : u*w ≤ 2*((k-1)*m)) (h₂ : u*w ≤ 2*(d+2*u.choose (k-1)*k))
    (hd : (v-u-(k-1))*d ≤ u*v.choose (k-1))
    (ha : 1 < (a:ℝ)) (hr : 0 ≤ r)
    (hw : ((a:ℝ)-1)*((k-1:ℕ):ℝ)*v.choose (k-1) ≤ a*(v:ℝ)*w)
    (hm : (m:ℝ) ≤ M*v.choose (k-1))
    (ht : 2*a*M ≤ ((a:ℝ)-1)*t)
    (hd' : (v:ℝ) ≤ r*((v:ℝ)-t*v-((k-1:ℕ):ℝ)))
    (hg : 2*a*(r+2*t^(k-2)*k) < ((a:ℝ)-1)*((k-1:ℕ):ℝ)) :
    u = 0 := by
  have hs : (0:ℝ) < v.choose (k-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp : (0:ℝ) < ((k-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁' := Nat.cast_le (α := ℝ) |>.mpr h₁
  have h₂' := Nat.cast_le (α := ℝ) |>.mpr h₂
  have hd₀ := Nat.cast_le (α := ℝ) |>.mpr hd
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h₁' h₂' hd₀
  have e : (u:ℝ) ≤ t*v := by
    apply le_of_mul_le_mul_right _ (show 0 < ((a:ℝ)-1)*((k-1:ℕ):ℝ)*v.choose (k-1) from
      mul_pos (mul_pos (by linarith) hp) hs)
    linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) u),
      mul_le_mul_of_nonneg_left h₁' (show 0 ≤ (a:ℝ)*v by positivity),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*(a:ℝ)*v*((k-1:ℕ):ℝ) by positivity),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (v:ℝ)*((k-1:ℕ):ℝ)*v.choose (k-1) by positivity)]
  have g := choose_ratio (show 1 ≤ k-1 by omega) (by omega) hu e
  rw [show k-1-1=k-2 by omega] at g
  have e' : (v:ℝ) ≤ r*((v-u-(k-1):ℕ):ℝ) := by
    have h : (v:ℝ) ≤ ((v-u-(k-1):ℕ):ℝ)+u+((k-1:ℕ):ℝ) := by
      exact_mod_cast (show v ≤ v-u-(k-1)+u+(k-1) by omega)
    exact hd'.trans (mul_le_mul_of_nonneg_left (by linarith) hr)
  by_contra! he
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  linarith only [mul_le_mul_of_nonneg_left hw hu'.le,
    mul_le_mul_of_nonneg_left h₂' (show 0 ≤ (a:ℝ)*v by positivity),
    mul_le_mul_of_nonneg_left hd₀ (show 0 ≤ 2*(a:ℝ)*r by positivity),
    mul_le_mul_of_nonneg_right e' (show 0 ≤ 2*(a:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left g (show 0 ≤ 4*(a:ℝ)*k by positivity),
    mul_lt_mul_of_pos_right hg (mul_pos hu' hs)]

end Furedi.Small
