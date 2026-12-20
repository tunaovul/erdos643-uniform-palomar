module

public import Erdos643Exact.SevenPair

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sufficient inequalities for a weighted first moment, with an affine surcharge. -/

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

variable {u l c b₀ L e : ℝ} {b : ℕ}

structure RootTest (b : ℕ) (a t u l c b₀ L : ℝ) : Prop where
  pa : 0 < a
  pt : 0 < t
  pc : 0 < c
  cc : c^2 ≤ 1
  pL : 0 ≤ L
  pu : 0 ≤ u
  fixed : t*u ≤ a
  slope : u < 2*b₀
  second : l*b^2 ≤ (1-c^2)*(2*b₀-u)
  loss : ∃ m : ℝ, b₀^2 ≤ (2*b₀-u)*m ∧ u ≤ m ∧ m ≤ c*L ∧ 1 ≤ c*1.2 ∧
    (c*a+m)^2 ≤ 4*a*c^2*L ∧
    2*(c*a+m)*(c*t+1) ≤ 4*c^2*(a*1.2+t*L) ∧
    (c*t+1)^2 ≤ 4*t*c^2*1.2

lemma RootTest.lower (h : RootTest b a t u l c b₀ L) (hu : H ⊆ X.powersetCard b)
    (he : 0 ≤ e) (hs : 0 < s)
    (hp : ∀ i ∈ X, degree H i ≤ u*s+e)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ l*s)
    (hl₀ : 0 ≤ l) :
    c*(H.card:ℝ) - (L*s+1.2*e) ≤
      ((pairs H).card:ℝ)/rootDen (a*s+t*e) (pairs H).card := by
  obtain ⟨m,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h.loss
  have hh := degree_tangent (t := b₀*s+e) hu hp hl (mul_nonneg hl₀ hs.le)
  have g : (∑ i ∈ X, degree H i ^ 2) ≤
      (m*s+e)*H.card + (1-c^2)*(H.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(b₀*s+e)-(u*s+e) by
      linarith only [he,mul_lt_mul_of_pos_right h.slope hs])
    linarith only [hh,
      mul_le_mul_of_nonneg_right h.second (show 0 ≤ s*(H.card:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ s^2*H.card by positivity),
      mul_le_mul_of_nonneg_right h₂ (show 0 ≤ s*e*H.card by positivity),
      mul_le_mul_of_nonneg_right h.cc (show 0 ≤ e*(H.card:ℝ)^2 by positivity)]
  have ha := h.pa
  have ht := h.pt
  have hL := h.pL
  apply root_lower (H := m*s+e) (by positivity) (by positivity) h.pc
    (by positivity) (by positivity)
  · linarith only [pairs_lower hu,g]
  · linarith only [mul_le_mul_of_nonneg_right h₃ hs.le,mul_le_mul_of_nonneg_right h₄ he]
  linarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg s),
    mul_le_mul_of_nonneg_right h₆ (mul_nonneg hs.le he),
    mul_le_mul_of_nonneg_right h₇ (sq_nonneg e)]

end Weighted
end Furedi.Small
