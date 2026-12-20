module

public import Erdos643Exact.StarSums

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Positive parts of pair hits and products of point excesses. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

def over (F : Finset (Finset V)) (b d : ℝ) (y z : V) :=
  max 0 (hitPair F y z - b - d)

lemma over_pair (hu : F ⊆ X.powersetCard 4) (ne : y ≠ z)
    (hy : c ≤ degree F y) (hy' : degree F y ≤ d)
    (hz : c ≤ degree F z) (hz' : degree F z ≤ d) :
    (d-c)*over F c d y z ≤ (degree F y-c)*(degree F z-c) := by
  have h : 0 ≤ colSize X F y z := Nat.cast_nonneg _
  rw [over,hit_pair hu ne,mul_max_of_nonneg _ _ (sub_nonneg.mpr (hy.trans hy')),mul_zero]
  exact max_le (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz)) (by
    linarith only [mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hz'),
      mul_nonneg h (sub_nonneg.mpr (hy.trans hy'))])

lemma across_product (Y : Finset V) (f : V → ℝ) :
    Y.card * across Y (fun y z => f y * f z) ≤
      ((Y.card-1:ℕ):ℝ) * (∑ y ∈ Y, f y)^2 := by
  rcases Y.eq_empty_or_nonempty with h|h
  · simp [h]
  have e := across_full Y (fun y z => f y*f z)
  simp_rw [← mul_sum,← sum_mul,← sq] at e
  rw [Nat.cast_sub (card_pos.mpr h),Nat.cast_one]
  linarith only [congrArg (fun z => (Y.card:ℝ)*z) e,sq_sum_le_card_mul_sum_sq (s := Y) (f := f)]

lemma excess_total (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4)
    (hf : Admissible F) (_hc : F.card = bound X.card 4)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hm : MaxDegree F X x)
    (he : c = (F.card:ℝ)-bound (X.card-1) 4)
    (hl : e ≤ degree F x) (hr : degree F x ≤ d) :
    let v := X.card-1
    v*((d-c)*across (X.erase x) (over F c d)) ≤
      ((v-1:ℕ):ℝ)*(4*(F.card:ℝ)-e-v*c)^2 := by
  intro v
  let Y := X.erase x
  let f := fun i => degree F i-c
  have h (i : V) (h : i ∈ X) : c ≤ degree F i := by
    have g := hi i h _ (outside_sub hu) (hf.mono (filter_subset ..))
    rw [card_erase_of_mem h] at g
    linarith only [degree_outside F i,he,Nat.cast_le (α := ℝ) |>.mpr g]
  have eq : Y.card = v := card_erase_of_mem hx
  have p : (d-c)*across Y (over F c d) ≤ across Y (fun i j => f i*f j) := by
    rw [← across_mul]
    apply across_mono
    intro i hi j hj
    have a := (mem_erase.mp hi).2
    have b := (mem_erase.mp (mem_erase.mp hj).2).2
    exact over_pair hu (Ne.symm (mem_erase.mp hj).1) (h i a) ((hm i a).trans hr)
      (h j b) ((hm j b).trans hr)
  have q : (∑ i ∈ Y, f i) ≤ 4*(F.card:ℝ)-e-v*c := by
    unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,eq]
    have g := degree_sum hu
    rw [← add_sum_erase _ _ hx,Nat.cast_ofNat] at g
    unfold Y
    linarith only [g,hl]
  have b := across_product Y f
  rw [eq] at b
  exact (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)).trans
    (b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun i hi => sub_nonneg.mpr (h i (mem_erase.mp hi).2)) q 2) (by positivity)))

end Four
end Furedi.Small
