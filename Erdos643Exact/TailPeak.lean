module

public import Erdos643Exact.TailLoss

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! High degree forces all other peaks in a column below .30v. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma force_div (hv : 199 ≤ v) (hh : 3*(v:ℝ)/10 < h) :
    (((v-2).choose 3 / h:ℕ):ℝ) ≤ 56/100*(v:ℝ)^2 := by
  have e := Nat.div_mul_le_self ((v-2).choose 3) h
  have a := Nat.cast_le (α := ℝ) |>.mpr (e.trans (Nat.choose_le_choose 3 (show v-2 ≤ v by omega)))
  rw [Nat.cast_mul] at a
  have h₁ : (199:ℝ) ≤ v := by exact_mod_cast hv
  apply le_of_mul_le_mul_right _ (show 0 < (v:ℝ) by linarith)
  linarith only [a,bin3_le v,mul_le_mul_of_nonneg_left hh.le
    (Nat.cast_nonneg (α := ℝ) ((v-2).choose 3 / h)),show 0 ≤ (v:ℝ)^3 by positivity]

lemma force_bound (hv : 199 ≤ v) (hh : 3*(v:ℝ)/10 < h) :
    (v.choose 3:ℝ) < 41/100*(v.choose 3:ℝ) + forced v (h-1) := by
  have h₁ : (199:ℝ) ≤ v := by exact_mod_cast hv
  have hh' : 3*v < 10*h := by exact_mod_cast (show 3*(v:ℝ) < 10*h by linarith)
  let k := v-3-(h-1)
  have e : (v-3).choose 3 ≤ forced v (h-1) + k.choose 3 + (v-2).choose 3/h := by
    have a := Nat.div_le_div_right (show (v-2).choose 3-k.choose 3 ≤ (v-2).choose 3 by omega)
      (c := h)
    unfold forced k
    unfold k at a
    rw [show h-1+1=h by omega]
    omega
  have f := Nat.cast_le (α := ℝ) |>.mpr e
  rw [Nat.cast_add,Nat.cast_add] at f
  have g : 10*(k:ℝ)+10 ≤ 7*v := by
    exact_mod_cast (show 10*k+10 ≤ 7*v by unfold k; omega)
  have l := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k)
    (show (k:ℝ) ≤ 7/10*v-1 by linarith) 3
  have p := bin3 (v-3)
  rw [Nat.cast_sub (by omega : 3 ≤ v),Nat.cast_ofNat] at p
  linarith only [p,bin3 v,bin3_le k,f,l,force_div hv hh,bin3_ge hv,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v:ℝ)),h₁,sq_nonneg (v:ℝ)]

end Furedi.Small.Four
