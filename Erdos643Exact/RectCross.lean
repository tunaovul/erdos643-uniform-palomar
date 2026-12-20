module

public import Erdos643Exact.RectCount

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Squared disjointness discrepancy after the degree correction. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral.Rect
variable {V : Type*} [DecidableEq V] {X A I : Finset V} {F H S T : Finset (Finset V)}
    {f g : Finset V → ℝ} {k l i j n : ℕ} {x : V} {a b c d : ℝ}

def correction (X : Finset V) (H F : Finset (Finset V)) :=
  ∑ i ∈ X, (3*(F.card:ℝ)/X.card-degree F i)*degree H i

def mass (n k : ℕ) (m : ℝ) := m-m^2/N n k

lemma discrepancy (hn : 9 ≤ X.card) (hu : F ⊆ X.powersetCard 3)
    (hh : H ⊆ X.powersetCard 4) (a : ℝ) :
    dot (X.powersetCard 4) (centered X 4 H) (filtered X F a) =
      lost H F- H.card*((X.card-4).choose 3:ℝ)*avg X 3 F-
      (1-a)*((X.card-4-1).choose 2:ℝ)/B X.card 3*correction X H F := by
  have h : dot (X.powersetCard 4) (centered X 4 H) (filtered X F a) =
      ∑ A ∈ H, filtered X F a A := by
    unfold dot centered ind
    simp_rw [sub_mul,ite_mul,one_mul,zero_mul]
    rw [sum_sub_distrib,← mul_sum,filtered_sum hn hu,mul_zero,sub_zero,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hh]
  have e : ∑ A ∈ H, pointSum (coeff X 3 F) A = -correction X H F/B X.card 3 := by
    rw [sum_pointSum hh,correction,← sum_neg_distrib,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    unfold coeff offset degree
    rw [Nat.cast_ofNat]
    ring
  rw [h,sum_congr rfl (fun A ha => filtered_value hn hu (hh ha) a),sum_add_distrib,
    sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,e]
  unfold lost
  ring

lemma cross (hn : 9 ≤ X.card) (hu : F ⊆ X.powersetCard 3)
    (hh : H ⊆ X.powersetCard 4)
    (he : a^2*first X.card ≤ b) (he' : second X.card ≤ b) :
    (lost H F-H.card*((X.card-4).choose 3:ℝ)*avg X 3 F-
      (1-a)*((X.card-4-1).choose 2:ℝ)/B X.card 3*correction X H F)^2 ≤
        mass X.card 4 H.card * (b*mass X.card 3 F.card) := by
  rw [← discrepancy hn hu hh]
  have e (k : ℕ) (hk : k ≤ X.card) (G : Finset (Finset V)) (g : G ⊆ X.powersetCard k) :
      mass X.card k G.card = dot (X.powersetCard k) (centered X k G) (centered X k G) :=
    sub_eq_of_eq_add (constant_split hk g).1
  rw [e 4 (by omega) H hh,e 3 (by omega) F hu]
  apply le_trans _ (mul_le_mul_of_nonneg_left (filtered_norm hn hu he he') (dot_nonneg ..))
  unfold dot
  simp_rw [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Furedi.Spectral.Rect
