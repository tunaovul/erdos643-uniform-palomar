module

public import Erdos643Exact.ScoreValid

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sum the first moment, omitting the empty diagonal of point pairs. -/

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

variable {A B J P L c d m Z e u l g b₀ : ℝ}

variable {r I Y K : ℝ} {f : V → ℝ}

lemma score_sum (hr : ScoreTest (k-2) a t J u l c b₀ m B L r)
    (hg : 0 ≤ g) (hp : ∀ w ∈ X, 0 ≤ f w) (h₃ : (∑ i ∈ X, f i) ≤ 1)
    (hl : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X k F w y) i ≤ u*s+extra g s f w y)
    (hp' : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, ∀ j ∈ X, j ≠ i →
      degree ((col X k F w y).filter (i ∈ ·)) j ≤ l*s)
    (hs : 0 < s) (hn : 1 ≤ X.card) :
    let W := denRoot X k F a t g s f
    c*(∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card:ℝ)) -
      L*s*X.card*((X.card-1:ℕ):ℝ) - 2*r*g*s*X.card ≤
        ∑ w ∈ X, ∑ y ∈ X, score (J*s) (pairs (col X k F w y)).card (W w y) := by
  intro W
  have pr := hr.pr
  have h₁ : (∑ w ∈ X, ∑ y ∈ X, (c*((col X k F w y).card:ℝ) -
      (L*s+r*g*s*f w+r*g*s*f y)+(if w=y then L*s else 0))) ≤
      ∑ w ∈ X, ∑ y ∈ X, score (J*s) (pairs (col X k F w y)).card (W w y) := by
    refine sum_le_sum fun w hw => sum_le_sum fun y hy => ?_
    by_cases he : w = y
    · subst y
      have e : col X k F w w = ∅ := by ext; simp [col]
      rw [e,ite_eq_left rfl]
      simp only [pairs,empty_product,filter_empty,card_empty,score,Nat.cast_zero,zero_div]
      linarith only [mul_nonneg (show 0 ≤ r*g*s by positivity) (hp w hw)]
    rw [ite_eq_right he,add_zero,show W = denRoot X k F a t g s f from rfl,denRoot,ite_eq_left (And.intro hw hy),wtRoot]
    rw [show L*s+r*g*s*f w+r*g*s*f y = L*s+r*extra g s f w y by unfold extra; ring]
    exact hr.lower (filter_subset ..) (mul_nonneg (mul_nonneg hg hs.le)
      (add_nonneg (hp w hw) (hp y hy))) hs (hl w hw y hy) (hp' w hw y hy)
  have e : ∑ w ∈ X, ∑ y ∈ X, (if w=y then L*s else 0) = (X.card:ℝ)*(L*s) := by
    simp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h₁
  rw [Nat.cast_sub hn,Nat.cast_one]
  linarith only [h₁,e,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ r*g*s*(X.card:ℝ) by positivity)]

end Weighted
end Furedi.Small
