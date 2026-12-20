module

public import Erdos643Exact.DenRoot

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A general first-moment test for the chosen symmetric weights. -/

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

variable {u l c b₀ L g M I : ℝ} {f : V → ℝ}

lemma mass_root (hr : RootTest (k-2) a t u l c b₀ L)
    (hg : 0 ≤ g) (hl₀ : 0 ≤ l)
    (hp : ∀ w ∈ X, 0 ≤ f w) (h₃ : (∑ i ∈ X, f i) ≤ 1)
    (hl : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X k F w y) i ≤ u*s+extra g s f w y)
    (hp' : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, ∀ j ∈ X, j ≠ i →
      degree ((col X k F w y).filter (i ∈ ·)) j ≤ l*s)
    (hs : 0 < s)
    (h₂ : I*(X.card:ℝ)^2*s ≤ ∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card:ℝ))
    (hn : 0 < X.card)
    (he : 2.4*g < (c*I-L-M)*X.card) :
    M*(X.card:ℝ)^2*s < massSum X k F (denRoot X k F a t g s f) := by
  have h₁ : (∑ w ∈ X, ∑ y ∈ X, (c*((col X k F w y).card : ℝ) -
      (L*s+1.2*g*s*f w+1.2*g*s*f y))) ≤ massSum X k F (denRoot X k F a t g s f) := by
    unfold massSum
    rw [sum_comm (s := grid X k)]
    refine sum_le_sum fun w hw => ?_
    rw [sum_comm (s := grid X k)]
    refine sum_le_sum fun y hy => ?_
    rw [total_mark,denRoot,ite_eq_left (And.intro hw hy),wtRoot]
    rw [show L*s+1.2*g*s*f w+1.2*g*s*f y = L*s+1.2*extra g s f w y by unfold extra; ring]
    exact hr.lower (filter_subset ..) (mul_nonneg (mul_nonneg hg hs.le)
      (add_nonneg (hp w hw) (hp y hy))) hs (hl w hw y hy) (hp' w hw y hy) hl₀
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h₁
  have hv : (0:ℝ) < X.card := Nat.cast_pos.mpr hn
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hr.pc.le,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ g*(X.card:ℝ)*s by positivity),
    mul_lt_mul_of_pos_right he (mul_pos hv hs)]

end Weighted
end Furedi.Small
