module

public import Erdos643Exact.GraphPairs

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Both graph bounds for ordered disjoint pairs in unscaled units. -/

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

variable {u d p b c e m Z L J : ℝ}

def Envelope (u e d p : ℝ) : Prop :=
  (2*u-3)*d^2-(2*u^2-2*u-1+(2*u+1)*e)*d ≤ (2*u+1)*p ∧
  d^2-(2*u-1+e)*d ≤ p

lemma graph_quadratic (hu : H ⊆ X.powersetCard 2) (hu' : 0 ≤ u)
    (hm : ∀ i ∈ X, degree H i ≤ u)
    (he : ((pairs H).card:ℝ)-e*H.card ≤ p) : Envelope u e H.card p := by
  let z := degree H
  have sm : ∑ A ∈ H, pointSum z A = ∑ i ∈ X, z i ^ 2 := by
    rw [sum_pointSum hu]
    simp only [sq]; rfl
  have h (A : Finset V) (ha : A ∈ H) :
      2*u*pointSum z A + pointSum (fun i => z i^2) A ≤
        2*u^2 + pointSum z A ^ 2 := by
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu ha)
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp ca
    have g : 0 ≤ (u-z i)*(u-z j) := mul_nonneg
      (sub_nonneg.mpr (hm i (sa (by simp)))) (sub_nonneg.mpr (hm j (sa (by simp))))
    simp [pointSum,ne]
    linarith only [g]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sm,sum_const,nsmul_eq_mul] at hh
  have b : (∑ i ∈ X, z i ^ 2) ≤ u * (2*(H.card:ℝ)) := by
    have f := sum_le_sum (s := X) (fun i hi =>
      mul_le_mul_of_nonneg_right (hm i hi) (degree_nonneg H i))
    rw [← mul_sum,degree_sum hu,Nat.cast_ofNat] at f
    simpa only [z,sq] using f
  unfold z at *
  constructor
  · linarith only [hh,graph_product hu,
      mul_le_mul_of_nonneg_left (graph_pairs hu) (show 0 ≤ 2*u+1 by positivity),
      mul_le_mul_of_nonneg_left he (show 0 ≤ 2*u+1 by positivity)]
  linarith only [graph_pairs hu,he,b]

end Weighted
end Furedi.Small
