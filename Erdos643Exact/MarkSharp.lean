module

public import Erdos643Exact.SingleSharp

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The marking test with the exact single-point weight. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local
variable {r : ℕ} {a t b M : ℝ}
lemma mark_sharp (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hm : ((missing X k F x).card:ℝ) ≤ M*S X.card k)
    (ha : 0 < a)
    (hw : 2*a*S X.card k ≤ ((X.card-1:ℕ):ℝ)*weight (X.card-2*k) (k-1))
    (hr : 0 < r) (hr' : r ≤ k-1) (ht : 0 ≤ t)
    (hb : t*((X.card-1:ℕ):ℝ)+1 ≤ b*((X.card-1:ℕ):ℝ))
    (hg : ((r-1:ℕ):ℝ)*M+b^r*(k-1).choose r < a*t) :
    ((exceptional X k F x).card:ℝ) ≤ t*((X.card-1:ℕ):ℝ) := by
  let v := X.card-1
  have hs : 0 < S X.card k := S_pos (by omega)
  have hv : (0:ℝ) < v := Nat.cast_pos.mpr (by unfold v; omega)
  have aux : ∀ U ⊆ exceptional X k F x, (U.card:ℝ) ≤ t*v := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro; simp only [card_empty,Nat.cast_zero]; positivity
    | @insert i U hi ih =>
      intro hu
      let Y := insert i U
      have cy : (Y.card:ℝ) ≤ b*v := by
        unfold Y
        rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
        exact (add_le_add_left (ih ((subset_insert ..).trans hu)) _).trans hb
      have ny : Y.card ≤ v := (card_le_card (hu.trans exceptional_sub)).trans_eq (card_erase_of_mem hx)
      have hy := Nat.cast_le (α := ℝ) |>.mpr (mark_heavy hx hu hr hr' (by omega))
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hy
      have e := mark_cost hr' (by unfold v; omega) ny cy
      have z : (Y.card:ℝ)*weight (X.card-2*k) (k-1) ≤
          2*(((r-1:ℕ):ℝ)*M+b^r*(k-1).choose r)*S X.card k := by
        unfold S Y v at *
        linarith only [hy,e,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (r-1))]
      apply le_of_mul_le_mul_right _ (mul_pos ha hs)
      change (Y.card:ℝ)*_ ≤ _
      linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) Y.card),
        mul_le_mul_of_nonneg_left z hv.le,
        mul_lt_mul_of_pos_right hg (mul_pos hv hs)]
  exact aux _ (Subset.refl _)


lemma sharp_test {j : ℝ} (hk : 4 ≤ k) (hn : 2*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hm : ((missing X k F x).card:ℝ) ≤ M*S X.card k)
    (ha : 0 < a)
    (hw : 2*a*S X.card k ≤ ((X.card-1:ℕ):ℝ)*weight (X.card-2*k) (k-1))
    (hr : 0 < r) (hr' : r ≤ k-1) (ht : 0 ≤ t)
    (hb : t*((X.card-1:ℕ):ℝ)+1 ≤ b*((X.card-1:ℕ):ℝ))
    (hg : ((r-1:ℕ):ℝ)*M+b^r*(k-1).choose r < a*t)
    (hj : 0 ≤ j) (hd : 1 ≤ j*(1-t)) (h : j+t^(k-2)*k < a) :
    exceptional X k F x = ∅ := by
  have hu' := mark_sharp (by omega) (by omega) hx hm ha hw hr hr' ht hb hg
  have g := (exceptional_exact hk hn hx hu hf hc hi).2
  have md := mixed_exact (by omega) (by omega) hx hu hf
  rw [regular,card_sdiff_of_subset exceptional_sub,card_erase_of_mem hx] at md
  have hs := card_le_card (exceptional_sub (F := F) (X := X) (k := k) (x := x))
  rw [card_erase_of_mem hx] at hs
  exact card_eq_zero.mp (single_sharp hk (by omega) hs g md hw hj hu' hd h)

end Furedi.Small
