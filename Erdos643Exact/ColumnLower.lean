module

public import Erdos643Exact.Local

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A first moment estimate for the weighted count in EXTENSION_K4 §2. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {H : Finset (Finset V)}
    {b : ℕ} {u L s : ℝ}

lemma degree_nonneg (H : Finset (Finset V)) (x : V) : 0 ≤ degree H x := Nat.cast_nonneg _

lemma degree_sq (hu : H ⊆ X.powersetCard b)
    (hp : ∀ i ∈ X, degree H i ≤ u)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ L)
    (hl₀ : 0 ≤ L) :
    u * (∑ i ∈ X, degree H i ^ 2) ≤
      u^2 * H.card + L * ((b : ℝ)*H.card)^2 := by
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
  have h₂ : u*(∑ A ∈ H, f A) ≤ u^2 * H.card + L*((b:ℝ)*H.card)^2 := by
    have hh : 0 ≤ ∑ A ∈ H, (f A-u)^2 := sum_nonneg fun A _ => sq_nonneg _
    simp_rw [sub_sq, mul_right_comm (2:ℝ) (f _) u, sum_add_distrib,sum_sub_distrib,
      ← mul_sum, sum_const,nsmul_eq_mul] at hh
    linarith only [hh,h₁]
  rwa [sm] at h₂

def pairs (H : Finset (Finset V)) := (H ×ˢ H).filter fun t => Disjoint t.1 t.2

lemma pairs_lower (hu : H ⊆ X.powersetCard b) :
    (H.card : ℝ)^2 ≤ (pairs H).card + ∑ i ∈ X, degree H i ^ 2 := by
  have h : (H ×ˢ H).card ≤ (pairs H).card + ∑ A ∈ H, ∑ B ∈ H, (A ∩ B).card := by
    rw [pairs,card_eq_sum_ones (s := H ×ˢ H),card_eq_sum_ones (s := filter _ _),
      sum_filter,sum_product,sum_product,← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    simp only
    split
    · omega
    · rename_i hn
      rw [zero_add]
      exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hn)
  rw [card_product,← sq,sum_intersections hu] at h
  unfold degree deg at *
  exact_mod_cast h

lemma first_lower (hu : H ⊆ X.powersetCard b)
    (hp : ∀ i ∈ X, degree H i ≤ u)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ L)
    (hl₀ : 0 ≤ L) (hu₀ : 0 < u) (hs : 0 < s) (hle : 100 * L * (b:ℝ)^2 ≤ u) :
    99/100 * (H.card : ℝ) - (u+2*s) ≤ ((pairs H).card : ℝ) / (H.card+2*s) := by
  rw [le_div_iff₀ (by positivity)]
  have h : (∑ i ∈ X, degree H i ^ 2) ≤ u * H.card + (H.card:ℝ)^2/100 := by
    apply le_of_mul_le_mul_left _ hu₀
    linarith only [degree_sq hu hp hl hl₀,
      mul_le_mul_of_nonneg_right hle (sq_nonneg (H.card:ℝ))]
  linarith only [pairs_lower hu,h,mul_pos hu₀ hs,sq_nonneg s,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) H.card) hs.le]

end Furedi.Columns
