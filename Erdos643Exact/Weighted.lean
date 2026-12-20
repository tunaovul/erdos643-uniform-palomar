module

public import Erdos643Exact.SharpUpper

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Arbitrary symmetric denominators for common columns. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

structure Valid (X : Finset V) (k : ℕ) (F : Finset (Finset V))
    (W : V → V → ℝ) (a t : ℝ) : Prop where
  comm : ∀ i j, W i j = W j i
  ha : 0 < a
  ht : 0 < t
  base : ∀ i j, a ≤ W i j
  sq : ∀ i j, ((pairs (col X k F i j)).card:ℝ) ≤ (W i j)^2
  deg : ∀ i j l, t*degree (col X k F i j) l ≤ W i j

lemma Valid.pos (h : Valid X k F W a t) (i j : V) : 0 < W i j := h.ha.trans_le (h.base ..)

def mark (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (W : V → V → ℝ) (t : Rows V) (w y : V) :=
  if t ∈ pairs (col X k F w y) then (W w y : ℝ)⁻¹ else 0

lemma total_mark (X : Finset V) (F : Finset (Finset V)) (k : ℕ) (W : V → V → ℝ) (w y : V) :
    (∑ t ∈ grid X k, mark X k F W t w y) =
      ((pairs (col X k F w y)).card : ℝ) / (W w y) := by
  unfold mark
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (grid_sub ..),sum_const,
    nsmul_eq_mul,div_eq_mul_inv]

def joint (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (W : V → V → ℝ) (w y z : V) :=
  ∑ t ∈ grid X k, mark X k F W t w y * mark X k F W t w z

lemma joint_eq (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (W : V → V → ℝ) (w y z : V) :
    joint X k F W w y z =
    ((pairs (col X k F w y ∩ col X k F w z)).card : ℝ) /
      ((W w y)*(W w z)) := by
  have e : (grid X k).filter (fun t =>
      t ∈ pairs (col X k F w y) ∧ t ∈ pairs (col X k F w z)) =
      pairs (col X k F w y ∩ col X k F w z) := by
    ext t
    rw [mem_filter,and_iff_right_of_imp (fun h => grid_sub _ _ _ _ _ h.1)]
    simp only [pairs,mem_filter,mem_product,mem_inter]
    tauto
  unfold joint mark
  simp_rw [ite_mul,zero_mul,mul_ite_zero,← ite_and]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_inv]


lemma joint_one (h : Valid X k F W a t) (w y z : V) :
    joint X k F W w y z ≤ 1 := by
  rw [joint_eq,div_le_iff₀ (mul_pos (h.pos ..) (h.pos ..)),one_mul]
  let C := col X k F w y ∩ col X k F w z
  have g (U : Finset (Finset V)) (hU : C ⊆ U) : pairs C ⊆ pairs U := by
    intro r hr
    exact mem_filter.mpr ⟨product_subset_product hU hU (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
  have g₁ := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (g _ inter_subset_left))).trans (h.sq w y)
  have g₂ := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (g _ inter_subset_right))).trans (h.sq w z)
  rcases le_total (W w y) (W w z) with e|e
  · exact g₁.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left e (h.pos ..).le)
  exact g₂.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right e (h.pos ..).le)

def massSum (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (W : V → V → ℝ) :=
  ∑ t ∈ grid X k, ∑ w ∈ X, ∑ y ∈ X, mark X k F W t w y

end Weighted
end Furedi.Small

