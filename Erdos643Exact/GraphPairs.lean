module

public import Erdos643Exact.PairScore

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Count coincident edges just once in a graph. -/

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

variable {r : ℝ} {K G : Finset (Finset V)}

lemma graph_pairs (hu : H ⊆ X.powersetCard 2) :
    (H.card : ℝ)^2+H.card ≤ (pairs H).card + ∑ i ∈ X, degree H i ^ 2 := by
  have h : (H ×ˢ H).card + H.card ≤ (pairs H).card + ∑ A ∈ H, ∑ B ∈ H, (A ∩ B).card := by
    rw [pairs,card_eq_sum_ones (s := H ×ˢ H),card_eq_sum_ones (s := H),
      card_eq_sum_ones (s := filter _ _),sum_filter,sum_product,sum_product,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun A ha => ?_
    conv_lhs => rhs; rw [← sum_ite_eq_of_mem H A (fun _ => (1:ℕ)) ha]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    by_cases e : A = B
    · subst B
      simp [(mem_powersetCard.mp (hu ha)).2]
    simp only [ite_eq_right e,add_zero]
    split
    · omega
    · rename_i hn
      rw [zero_add]
      exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hn)
  rw [card_product,← sq,sum_intersections hu] at h
  unfold degree deg at *
  exact_mod_cast h

lemma graph_product (hu : H ⊆ X.powersetCard 2) :
    (∑ A ∈ H, (pointSum (degree H) A)^2) + (∑ i ∈ X, degree H i^2) ≤
      (∑ A ∈ H, pointSum (fun i => (degree H i)^2) A) + (2*(H.card:ℝ))^2 := by
  let z := degree H
  let f := pointSum z
  have e : ∑ i ∈ X, z i = 2*(H.card:ℝ) := by simpa using degree_sum hu
  change (∑ A ∈ H, (f A)^2) + (∑ i ∈ X, z i^2) ≤ _
  simp_rw [sq (f _)]
  rw [show (∑ A ∈ H, f A*f A) = dot H (pointSum z) f from rfl,
    dot_pointSum hu,sum_pointSum hu,← e,sq (∑ i ∈ X, z i),sum_mul,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have m : moment H f {i} + z i ≤ (z i)^2 + ∑ j ∈ X, z j := by
    have ee : through H {i} = H.filter (i ∈ ·) := by ext; simp
    rw [moment,ee,show f = pointSum z from rfl,
      sum_pointSum ((filter_subset _ H).trans hu),
      ← sum_ite_eq_of_mem X i (fun _ => (z i)^2) hi]
    conv_lhs => rhs; rw [← sum_ite_eq_of_mem X i (fun _ => z i) hi]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,filter_filter]
      simp only [and_self]
      exact le_of_eq (by rw [sq]; rfl)
    have g : ((H.filter (i ∈ ·)).filter (j ∈ ·)).card ≤ 1 := by
      have a := (Local.through_le H (show ({i,j} : Finset V).card = 2 by simp [Ne.symm h])).trans
        (Local.maxThrough_full hu)
      simpa [through,filter_filter,insert_subset_iff,and_comm] using a
    rw [ite_eq_right (Ne.symm h),ite_eq_right (Ne.symm h),zero_add,add_zero]
    exact mul_le_of_le_one_right (degree_nonneg ..) (by exact_mod_cast g)
  change z i * _ + z i^2 ≤ z i^2*z i+z i*_
  linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ z i from degree_nonneg ..)]

end Weighted
end Furedi.Small
