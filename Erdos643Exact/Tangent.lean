module

public import Erdos643Exact.ColumnCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Center the degree sum at an adjustable value in the second moment estimate. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {b : ℕ} {u L t B e : ℝ} {H : Finset (Finset V)}

lemma degree_tangent (hu : H ⊆ X.powersetCard b)
    (hp : ∀ i ∈ X, degree H i ≤ u)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ L)
    (hl₀ : 0 ≤ L) :
    (2*t-u) * (∑ i ∈ X, degree H i ^ 2) ≤
      t^2 * H.card + L * ((b : ℝ)*H.card)^2 := by
  let z := degree H
  let f := pointSum z
  have sm : ∑ A ∈ H, f A = ∑ i ∈ X, z i ^ 2 := by
    rw [show f = pointSum z from rfl,sum_pointSum hu]
    simp only [sq]; rfl
  have hz : ∑ i ∈ X, z i = (b:ℝ)*H.card := degree_sum hu
  have h₁ : (∑ A ∈ H, f A ^ 2) ≤ u * (∑ A ∈ H, f A) + L*((b:ℝ)*H.card)^2 := by
    simp_rw [sq (f _)]
    rw [show (∑ A ∈ H, f A * f A) = dot H (pointSum z) f from rfl,
      dot_pointSum hu,sm,← hz,sq (∑ i ∈ X, z i),← mul_assoc L,
      mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h₂ : moment H f {i} ≤ u*z i + L*(∑ j ∈ X, z j) := by
      have ee : through H {i} = H.filter (i ∈ ·) := by ext; simp
      rw [moment,ee,show f = pointSum z from rfl,
        sum_pointSum ((filter_subset _ H).trans hu),mul_sum,
        ← sum_ite_eq_of_mem X i (fun _ => u*z i) hi,← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      by_cases e : j = i
      · subst j
        rw [ite_eq_left rfl,filter_filter]
        simp only [and_self]
        change z i * z i ≤ u * z i + L * z i
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hp i hi) (degree_nonneg ..))
          (mul_nonneg hl₀ (degree_nonneg ..))
      · rw [ite_eq_right (Ne.symm e),zero_add,mul_comm L]
        exact mul_le_mul_of_nonneg_left (hl i hi j hj e) (degree_nonneg ..)
    exact (mul_le_mul_of_nonneg_left h₂ (degree_nonneg ..)).trans_eq (by ring)
  have h₂ : (2*t-u)*(∑ A ∈ H, f A) ≤ t^2 * H.card + L*((b:ℝ)*H.card)^2 := by
    have hh : 0 ≤ ∑ A ∈ H, (f A-t)^2 := sum_nonneg fun A _ => sq_nonneg _
    simp_rw [sub_sq, mul_right_comm (2:ℝ) (f _) t, sum_add_distrib,sum_sub_distrib,
      ← mul_sum, sum_const,nsmul_eq_mul] at hh
    linarith only [hh,h₁]
  rwa [sm] at h₂

def denom (B : ℝ) (H : Finset (Finset V)) := max (H.card:ℝ) (0.4*B)

omit [DecidableEq V] in
lemma denom_pos (hB : 0 < B) (H : Finset (Finset V)) : 0 < denom B H :=
  lt_of_lt_of_le (by positivity) (le_max_right ..)

lemma tangent_lower (hu : H ⊆ X.powersetCard b) (he : 0 ≤ e) (hB : 0 < B)
    (hp : ∀ i ∈ X, degree H i ≤ 0.25*B+e)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ L)
    (hl₀ : 0 ≤ L) (hle : 80 * L * (b:ℝ)^2 ≤ 11 * B) :
    0.75*(H.card:ℝ) - (0.30*B+e) ≤ ((pairs H).card:ℝ) / denom B H := by
  have hh := degree_tangent (t := 0.4*B+e) hu hp hl hl₀
  have h : (∑ i ∈ X, degree H i ^ 2) ≤
      (0.30*B+e)*H.card + (H.card:ℝ)^2/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(0.4*B+e)-(0.25*B+e) by linarith)
    linarith only [hh,mul_le_mul_of_nonneg_right hle (sq_nonneg (H.card:ℝ)),
      show 0 ≤ B^2*H.card by positivity,show 0 ≤ B*e*H.card by positivity,
      show 0 ≤ e*(H.card:ℝ)^2 by positivity]
  rcases le_or_gt (H.card:ℝ) (0.4*B) with hm|hm
  · exact le_trans (by linarith only [hm,he]) (div_nonneg (Nat.cast_nonneg _) (denom_pos hB H).le)
  rw [le_div_iff₀ (denom_pos hB H),denom,max_eq_left hm.le]
  linarith only [pairs_lower hu,h]

end Furedi.Small
