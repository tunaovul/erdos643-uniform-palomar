module

public import Erdos643Exact.TailOuter

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A stopped greedy construction contradicts the cover bound. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma cover_small (hv : 199 ≤ v) (hu : 2 ≤ u) (ht : 100*u ≤ 32*v) :
    (coverCap v u:ℝ) < (((v-u:ℕ):ℝ)+1)*
      (((v:ℝ)-6)^3-((v:ℝ)-6-u)^3)/4 := by
  let w := v-u
  have hw : 20 ≤ w := by unfold w; omega
  have wv : (w:ℝ) = (v:ℝ)-u := Nat.cast_sub (by omega)
  have h₁ : (199:ℝ) ≤ v := by exact_mod_cast hv
  have h₂ : (2:ℝ) ≤ u := by exact_mod_cast hu
  have h₃ : 100*(u:ℝ) ≤ 32*v := by exact_mod_cast ht
  have gap : (u:ℝ) ≤ 19 ∨ 20 ≤ (u:ℝ) := by exact_mod_cast (show u ≤ 19 ∨ 20 ≤ u by omega)
  have l := outer_terms h₁ h₂ h₃ wv gap
  have a := mul_le_mul_of_nonneg_left (outer_poly (u := u) hw) (Nat.cast_nonneg (α := ℝ) w)
  have b : (u:ℝ)*v.choose 3 ≤ ((w:ℝ)+1)*(246/1000*(u*v^2:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left (bin3_le v) (Nat.cast_nonneg (α := ℝ) u),
      mul_le_mul_of_nonneg_right (show (v:ℝ) ≤ 6*((w:ℝ)+1)*(246/1000) by linarith)
        (show 0 ≤ (u:ℝ)*v^2 by positivity)]
  unfold coverCap
  dsimp only
  push_cast
  rw [show v-u = w from rfl]
  linarith only [b,mul_lt_mul_of_pos_left (show
    (w:ℝ)*outerCap u (w-1)+u.choose 3*5+246/1000*(u*v^2:ℝ) <
      (((v:ℝ)-6)^3-((v:ℝ)-6-u)^3)/4 by linarith only [l,a,bin3_le u])
    (show 0 < (w:ℝ)+1 by positivity)]

lemma pad_stops (hn : 200 ≤ n) (hj : 1 ≤ j) (ht : 100*(2*j) ≤ 32*(n-1)) :
    coverCap (n-1) (2*j) < (n-1-2*j+1)*(3*padSum n j) := by
  have a := cover_small (v := n-1) (u := 2*j) (by omega) (by omega) ht
  have b := pad_cube (j := j) hn (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at a
  have e := mul_le_mul_of_nonneg_left b (show 0 ≤ ((n-1-2*j:ℕ):ℝ)+1 by positivity)
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,e]

end Furedi.Small.Four
