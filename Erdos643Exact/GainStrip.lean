module

public import Erdos643Exact.GainAverage

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Two chords give a uniform exclusion test on an entire interval of degrees. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a b u H g t e d : ℝ}

lemma gain_strip (hk : 1 ≤ k) (hH : 0 ≤ H) (ha : d < a) (hb : b-d < 1)
    (hab : a < b) (hg : 1 ≤ g)
    (ga : a ≤ u-H*price k (a-d)) (gb : b ≤ u-H*price k (b-d))
    (gt : 1-(b-d) ≤ g*(u-H*price k 1-b))
    (hl : a ≤ z) (hr : z ≤ b) (he : 0 ≤ e)
    (h : Gain k u H t (z+e)) : t ≤ z-d+g*e := by
  rcases le_or_gt t (a-d) with h₁|h₁
  · linarith only [h₁,hl,mul_nonneg (by linarith : 0 ≤ g) he]
  rcases le_or_gt t (b-d) with h₂|h₂
  · have l := price_line (m := 1) (c := d) hk hH (sub_pos.mpr ha) hb.le
      (sub_lt_sub_right hab d) h₁.le h₂ (by linarith only [ga]) (by linarith only [gb]) h
    linarith only [l,mul_le_mul_of_nonneg_right hg he]
  have hp : 0 < g := by linarith
  have l := price_line (m := 1/g) (c := b-1/g*(b-d)) hk hH
    (by linarith only [ha,hab] : 0 < b-d) le_rfl hb h₂.le h.1
    (by linarith only [gb]) (by field_simp; linarith only [gt]) h
  field_simp at l
  linarith only [l,mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hr)]

lemma surplus_ratio (hk : 2 ≤ k) (hn : k ≤ n) (x : V) (F : Finset (Finset V)) :
    surplus n k F x = degree F x / S n k - ((k-1:ℕ):ℝ)/((n-1:ℕ):ℝ) := by
  rw [surplus,sub_div,S_sub_B hk hn]
  congr 1
  rw [div_eq_div_iff (S_pos hn).ne' (Nat.cast_pos.mpr (by omega) : (0:ℝ) < ((n-1:ℕ):ℝ)).ne',
    mul_comm]
  have h := Local.incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ n-1 by omega)
  rw [show n-1-1=n-2 by omega,show k-1-1=k-2 by omega] at h
  exact h

end Furedi.Small
