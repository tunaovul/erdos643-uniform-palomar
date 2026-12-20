module

public import Erdos643Exact.FiveHigh

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The maximum excess is at least the mean. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma surplus_max (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hc : F.card = bound X.card k)
    (hm : MaxDegree F X x) (hz : surplus X.card k F x < z)
    (he : z*X.card + ((k-1:ℕ):ℝ)/((X.card-1:ℕ):ℝ) ≤ 1) : False := by
  have hs := S_pos (show k ≤ X.card by omega)
  have hv : (0:ℝ) < ((X.card-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have g := sum_le_card_nsmul _ _ _ hm
  rw [nsmul_eq_mul,degree_sum hu,hc,← M] at g
  rw [surplus_ratio (by omega) (by omega),sub_lt_iff_lt_add,div_lt_iff₀ hs] at hz
  have h : (X.card:ℝ)*(z+((k-1:ℕ):ℝ)/((X.card-1:ℕ):ℝ)) ≤ k := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hv,Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one] at he
    rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one]
    have : 1 < (X.card:ℝ) := by exact_mod_cast (show 1 < X.card by omega)
    rw [mul_add,← le_sub_iff_add_le',← mul_div_assoc,div_le_iff₀ (sub_pos.mpr this)]
    linarith only [he]
  rw [M_eq] at g
  linarith only [g,mul_lt_mul_of_pos_left hz ha,mul_le_mul_of_nonneg_right h hs.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) ((X.card-1)/k))]

end Furedi.Small
