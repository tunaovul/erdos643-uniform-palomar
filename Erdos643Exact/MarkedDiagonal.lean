module

public import Erdos643Exact.NineCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keep the diagonal in the second moment of intersecting pairs. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

lemma with_diagonal (X : Finset V) (f : V → V → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hs : ∀ x y, f x y = f y x)
    (hi : ∀ x y u v, f x y ≠ 0 → f u v ≠ 0 → ¬ Disjoint ({x,y} : Finset V) {u,v}) :
    (∑ x ∈ X, ∑ y ∈ X, f x y)^2 + 2 * (∑ x ∈ X, ∑ y ∈ X, f x y * f x y) ≤
      4 * ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, f x y * f x z := by
  let r := fun x => ∑ y ∈ X, f x y
  let t := ∑ x ∈ X, r x
  have hr : ∀ x, 0 ≤ r x := fun x => sum_nonneg fun y _ => hf x y
  have hm : ∀ x ∈ X, ∀ y ∈ X, f x y ≠ 0 → t + 2*f x y ≤ 2*(r x + r y) := by
    intro x hx y hy h
    have hl : ∀ u ∈ X, r u + (if x = u then f u y else 0) + (if y = u then f u x else 0) ≤ (if x = u then r x else 0) +
        (if y = u then r y else 0) + f u x + f u y := by
      intro u hu
      by_cases a : x = u
      · subst u
        rw [ite_eq_left rfl]
        by_cases b : y = x
        · subst y
          simp only [ite_true]
          linarith only [hr x]
        simp only [ite_eq_right b,ite_true]
        linarith only [hf x x]
      by_cases b : y = u
      · subst u
        simp only [ite_true,ite_eq_right a]
        linarith only [hf y y]
      simp only [ite_eq_right b,ite_eq_right a,zero_add,add_zero]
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
    linarith only [hh,hs x y]
  have h : t^2 + 2*(∑ x ∈ X, ∑ y ∈ X, f x y * f x y) ≤ ∑ x ∈ X, ∑ y ∈ X, (2*(f x y*r x) + 2*(f y x*r y)) := by
    rw [sq,show t*t = (∑ x ∈ X, ∑ y ∈ X, f x y)*t from rfl,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    rw [hs y x]
    by_cases e : f x y = 0
    · simp [e]
    linarith only [mul_le_mul_of_nonneg_left (hm x hx y hy e) (hf x y)]
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm (f := fun x y => f y x * r y)] at h
  simp only [← mul_sum]
  change t^2 + 2*(∑ x ∈ X, ∑ y ∈ X, f x y * f x y) ≤ 4 * ∑ x ∈ X, ∑ y ∈ X, f x y * r x
  linarith

end Furedi.Small
