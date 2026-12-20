module

public import Erdos643Exact.MissingRows

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bounds for the point term from the excess above the deletion baseline. -/

@[expose] public section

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

open Rect
variable {c l u d m : ℝ}

omit [DecidableEq V] in
lemma budget_correction {f g : V → ℝ} (hg : ∑ y ∈ Y, g y = 0)
    (hf : ∑ y ∈ Y, f y = u)
    (hp : ∀ y ∈ Y, 0 ≤ f y) (hd : ∀ y ∈ Y, f y ≤ d)
    (hc : ∀ y ∈ Y, g y ≤ c) (b : ℝ) :
    (∑ y ∈ Y, g y*(f y+b-g y)) ≤ min (c*u) ((d-u/Y.card)*u/4) := by
  have h₁ : ∀ y ∈ Y, g y*(f y+b-g y) ≤ c*f y + b*g y := by
    intro y hy
    linarith only [sq_nonneg (g y),mul_le_mul_of_nonneg_right (hc y hy) (hp y hy)]
  have h₂ : ∀ y ∈ Y, 4*(g y*(f y+b-g y)) ≤
      (d-2*(u/Y.card))*f y+(u/Y.card)^2 + 4*(b+u/Y.card)*g y := by
    intro y hy
    linarith only [mul_le_mul_of_nonneg_right (hd y hy) (hp y hy),
      sq_nonneg (2*g y-(f y-u/Y.card))]
  apply le_min
  · have h := sum_le_sum h₁
    rwa [sum_add_distrib,← mul_sum,← mul_sum,hg,hf,mul_zero,add_zero] at h
  have h := sum_le_sum h₂
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hf,hg,
    mul_zero,add_zero,sum_const,nsmul_eq_mul] at h
  have e : (Y.card:ℝ)*(u/Y.card)^2 = (u/Y.card)*u := by
    by_cases p : Y.card = 0
    · simp [p]
    have : (Y.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p
    field_simp
  linarith only [h,e]

lemma offset_bound (hn : 10 ≤ Y.card) (hh : H ⊆ Y.powersetCard 4) (hf : F ⊆ Y.powersetCard 3)
    (he : ∀ y ∈ Y, 0 ≤ degree H y-degree F y-l ∧ degree H y-degree F y-l ≤ d)
    (hu : 4*(H.card:ℝ)-3*F.card-Y.card*l = u) :
    correction Y H F ≤ min (3*(F.card:ℝ)/Y.card*u) ((d-u/Y.card)*u/4) := by
  let c := 3*(F.card:ℝ)/Y.card
  let g := fun y => c-degree F y
  let f := fun y => degree H y-degree F y-l
  have hg : ∑ y ∈ Y, g y = 0 := by
    have p : (Y.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold g c
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ p,degree_sum hf,Nat.cast_ofNat,sub_self]
  have h : ∑ y ∈ Y, f y = u := by
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,degree_sum hh,degree_sum hf,
      Nat.cast_ofNat,Nat.cast_ofNat,hu]
  apply le_trans _ (budget_correction hg h (fun y hy => (he y hy).1) (fun y hy => (he y hy).2)
    (c := c) (fun y _ => sub_le_self _ (degree_nonneg ..)) (l+c))
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  unfold f g c
  ring

end Four
end Furedi.Small
