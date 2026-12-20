module

public import Erdos643Exact.ScoreLower

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Retain the omitted square from the degree second moment. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {b : ℕ} {u L t B e : ℝ} {H : Finset (Finset V)}

lemma degree_tangent_sharp (hu : H ⊆ X.powersetCard b)
    (hp : ∀ i ∈ X, degree H i ≤ u)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ L)
    (_hl₀ : 0 ≤ L) :
    (2*t-(u-L)) * (∑ i ∈ X, degree H i ^ 2) ≤
      t^2 * H.card + L * ((b : ℝ)*H.card)^2 := by
  let z := degree H
  let f := pointSum z
  have sm : ∑ A ∈ H, f A = ∑ i ∈ X, z i ^ 2 := by
    rw [show f = pointSum z from rfl,sum_pointSum hu]
    simp only [sq]; rfl
  have hz : ∑ i ∈ X, z i = (b:ℝ)*H.card := degree_sum hu
  have h₁ : (∑ A ∈ H, f A ^ 2) ≤ (u-L) * (∑ A ∈ H, f A) + L*((b:ℝ)*H.card)^2 := by
    simp_rw [sq (f _)]
    rw [show (∑ A ∈ H, f A * f A) = dot H (pointSum z) f from rfl,
      dot_pointSum hu,sm,← hz,sq (∑ i ∈ X, z i),← mul_assoc L,
      mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h₂ : moment H f {i} ≤ (u-L)*z i + L*(∑ j ∈ X, z j) := by
      have ee : through H {i} = H.filter (i ∈ ·) := by ext; simp
      rw [moment,ee,show f = pointSum z from rfl,
        sum_pointSum ((filter_subset _ H).trans hu),mul_sum,
        ← sum_ite_eq_of_mem X i (fun _ => (u-L)*z i) hi,← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      by_cases e : j = i
      · subst j
        rw [ite_eq_left rfl,filter_filter]
        simp only [and_self]
        change z i * z i ≤ (u-L) * z i + L * z i
        linarith only [mul_le_mul_of_nonneg_right (hp i hi) (degree_nonneg H i)]
      · rw [ite_eq_right (Ne.symm e),zero_add,mul_comm L]
        exact mul_le_mul_of_nonneg_left (hl i hi j hj e) (degree_nonneg ..)
    exact (mul_le_mul_of_nonneg_left h₂ (degree_nonneg ..)).trans_eq (by ring)
  have h₂ : (2*t-(u-L))*(∑ A ∈ H, f A) ≤ t^2 * H.card + L*((b:ℝ)*H.card)^2 := by
    have hh : 0 ≤ ∑ A ∈ H, (f A-t)^2 := sum_nonneg fun A _ => sq_nonneg _
    simp_rw [sub_sq, mul_right_comm (2:ℝ) (f _) t, sum_add_distrib,sum_sub_distrib,
      ← mul_sum, sum_const,nsmul_eq_mul] at hh
    linarith only [hh,h₁]
  rwa [sm] at h₂


end Furedi.Small
