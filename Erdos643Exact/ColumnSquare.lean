module

public import Erdos643Exact.Columns

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The common columns of a disjoint row pair intersect. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {w y z : V} {s : ℝ}

lemma intersect_square (X : Finset V) (f : V → V → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hs : ∀ x y, f x y = f y x)
    (hi : ∀ x y u v, f x y ≠ 0 → f u v ≠ 0 → ¬ Disjoint ({x,y} : Finset V) {u,v}) :
    (∑ x ∈ X, ∑ y ∈ X, f x y)^2 ≤
      4 * ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f x y * f x z := by
  let r := fun x => ∑ y ∈ X, f x y
  let t := ∑ x ∈ X, r x
  have hr : ∀ x, 0 ≤ r x := fun x => sum_nonneg fun y _ => hf x y
  have hm : ∀ x ∈ X, ∀ y ∈ X, f x y ≠ 0 → t ≤ 2*(r x + r y) := by
    intro x hx y hy h
    have hl : ∀ u ∈ X, r u ≤ (if x = u then r x else 0) +
        (if y = u then r y else 0) + f u x + f u y := by
      intro u hu
      by_cases a : x = u
      · subst u
        rw [ite_eq_left rfl]
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
          (le_add_of_nonneg_right (by split; exact hr _; exact le_rfl)) (hf ..)) (hf ..)
      rw [ite_eq_right a,zero_add]
      by_cases b : y = u
      · subst u
        rw [ite_eq_left rfl]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hf ..)) (hf ..)
      rw [ite_eq_right b,zero_add]
      have e : r u ≤ ∑ v ∈ X, ((if x = v then f u x else 0) +
          (if y = v then f u y else 0)) := by
        apply sum_le_sum
        intro v _
        by_cases c : x = v
        · subst v
          rw [ite_eq_left rfl]
          exact le_add_of_nonneg_right (by split; exact hf ..; exact le_rfl)
        by_cases d : y = v
        · subst v
          rw [ite_eq_left rfl]
          exact le_add_of_nonneg_left (by split; exact hf ..; exact le_rfl)
        have e : f u v = 0 := by
          by_contra hn
          exact hi x y u v h hn (by simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d])
        simp [e,c,d]
      simpa [sum_add_distrib,hx,hy] using e
    have hh := sum_le_sum hl
    have eq : ∀ v, (∑ u ∈ X, f u v) = r v := fun v => sum_congr rfl fun u _ => hs u v
    simp only [sum_add_distrib,sum_ite_eq,hx,hy,ite_true,eq] at hh
    unfold t
    linarith
  have h : t^2 ≤ ∑ x ∈ X, ∑ y ∈ X, (2*(f x y*r x) + 2*(f y x*r y)) := by
    rw [sq,show t*t = (∑ x ∈ X, ∑ y ∈ X, f x y)*t from rfl,sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [sum_mul]
    refine sum_le_sum fun y hy => ?_
    rw [hs y x]
    by_cases e : f x y = 0
    · simp [e]
    linarith only [mul_le_mul_of_nonneg_left (hm x hx y hy e) (hf x y)]
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm (f := fun x y => f y x * r y)] at h
  simp only [← mul_sum]
  change t^2 ≤ 4 * ∑ x ∈ X, ∑ y ∈ X, f x y * r x
  linarith

abbrev Rows (V : Type*) := Finset V × Finset V

def score (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) (t : Rows V) (w y : V) :=
  if t ∈ pairs (col X k F w y) then ((col X k F w y).card + 2*s : ℝ)⁻¹ else 0

lemma score_sq (hk : 4 ≤ k) (hf : Admissible F) (hs : 0 < s) (X : Finset V) (t : Rows V) :
    (∑ x ∈ X, ∑ y ∈ X, score X k F s t x y)^2 ≤
      4 * ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, score X k F s t x y * score X k F s t x z := by
  apply intersect_square
  · intro x y
    unfold score
    split <;> positivity
  · intro x y
    rw [score,score,col_comm X k F x y]
  intro x y u v a b
  have h : ∀ i j, score X k F s t i j ≠ 0 →
      t.1 ∈ col X k F i j ∧ t.2 ∈ col X k F i j ∧ Disjoint t.1 t.2 := by
    intro i j e
    unfold score at e
    split at e
    · rename_i ht
      exact ⟨(mem_product.mp (mem_filter.mp ht).1).1,(mem_product.mp (mem_filter.mp ht).1).2,
        (mem_filter.mp ht).2⟩
    contradiction
  obtain ⟨a₁,a₂,d⟩ := h x y a
  obtain ⟨b₁,b₂,_⟩ := h u v b
  have c := (mem_powersetCard.mp (mem_filter.mp a₁).1).2
  exact hf.common_completions (card_pos.mp (by omega)) (insert_nonempty ..) d
    (disjoint_union_right.mpr ⟨(col_union a₁).1,(col_union a₂).1⟩)
    (disjoint_union_right.mpr ⟨(col_union b₁).1,(col_union b₂).1⟩)
    (col_union a₁).2 (col_union a₂).2 (col_union b₁).2 (col_union b₂).2

end Furedi.Columns
