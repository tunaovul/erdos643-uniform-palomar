module

public import Erdos643Exact.MarkHeavy

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A barrier for the size of every subset of exceptional points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local
variable {r v u p a : ℕ} {t b M : ℝ}

lemma mark_cost (hr : r ≤ p) (hv : 0 < v) (hu : u ≤ v) (ht : (u:ℝ) ≤ b*v) :
    (u.choose r:ℝ)*(v-r).choose (p-r) ≤ b^r*p.choose r*(v.choose p:ℝ) := by
  have h : (u.choose r:ℝ) ≤ b^r*(v.choose r:ℝ) :=
    (fraction_choose hu hv).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr hv)).mpr ht) _)
      (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) ((v-r).choose (p-r)))).trans
  rw [mul_assoc,mul_assoc,← Nat.cast_mul,← Nat.cast_mul,← Nat.choose_mul hr,mul_comm (p.choose r)]

lemma mark_limit (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hm : ((missing X k F x).card:ℝ) ≤ M*S X.card k)
    (ha : 1 < (a:ℝ)) (hw : a*k*(k-2) ≤ X.card-1-1)
    (hr : 0 < r) (hr' : r ≤ k-1) (ht : 0 ≤ t)
    (hb : t*((X.card-1:ℕ):ℝ)+1 ≤ b*((X.card-1:ℕ):ℝ))
    (hg : 2*a*(((r-1:ℕ):ℝ)*M+b^r*(k-1).choose r) <
      ((a:ℝ)-1)*((k-1:ℕ):ℝ)*t) :
    ((exceptional X k F x).card:ℝ) ≤ t*((X.card-1:ℕ):ℝ) := by
  let v := X.card-1
  let p := k-1
  have hs : 0 < S X.card k := S_pos (by omega)
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (by unfold p; omega)
  have hv : (0:ℝ) < v := Nat.cast_pos.mpr (by unfold v; omega)
  have wi := incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ X.card-1 by omega)
  rw [show k-1-1=k-2 by omega] at wi
  have sw := single_weight hk (by omega : 2*k ≤ X.card-1) hw
  rw [Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at sw
  have g : ((a:ℝ)-1)*((k-1:ℕ):ℝ)*S X.card k ≤ a*(v:ℝ)*weight (X.card-2*k) (k-1) := by
    unfold S v
    linarith only [mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg (α := ℝ) (X.card-1)),
      congrArg (fun z : ℝ => (a-1:ℝ)*z) wi]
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
      apply le_of_mul_le_mul_right _ (mul_pos (mul_pos (sub_pos.mpr ha) hp) hs)
      change (Y.card:ℝ)*_ ≤ _
      unfold p
      linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) Y.card),
        mul_le_mul_of_nonneg_left z (show 0 ≤ (a:ℝ)*v by positivity),
        mul_lt_mul_of_pos_right hg (mul_pos hv hs)]
  exact aux _ (Subset.refl _)

end Furedi.Small
