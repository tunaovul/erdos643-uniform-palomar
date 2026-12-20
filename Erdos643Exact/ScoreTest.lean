module

public import Erdos643Exact.ScoreTangent

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Polynomial tests for an affine lower bound on each column score. -/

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

variable {b : ℕ} {r : ℝ}

structure ScoreTest (b : ℕ) (a t J u l c b₀ m B L r : ℝ) : Prop where
  pa : 0 < a
  pt : 0 < t
  pj : 0 < J
  pc : 0 < c
  cc : c^2 ≤ 1
  pr : 0 ≤ r
  pl : 0 ≤ l
  pb : 0 < B
  fixed : t*u ≤ a
  slope : u-l < 2*b₀
  second : l*b^2 ≤ (1-c^2)*(2*b₀-(u-l))
  tangent : b₀^2 ≤ (2*b₀-(u-l))*m
  extra : u-l ≤ m
  rate : 1 ≤ c*r
  sqrt1 : m ≤ 2*c*(L-J/2)
  sqrt2 : m*(a+(L-J/2)) ≤ c*(2*a*(L-J/2)+(L-J/2)^2)
  sqrt3 : m*r+(a+(L-J/2)) ≤ 2*c*(a+(L-J/2))*r
  den1 : a^2 ≤ B*(a-J/2)
  den2 : 2*a ≤ B+(a-J/2)
  quad1 : (c*B+m)^2 ≤ 4*B*c^2*L
  quad2 : 2*(c*B+m)*(c*t+1) ≤ 4*c^2*(B*r+t*L)
  quad3 : (c*t+1)^2 ≤ 4*t*c^2*r

lemma ScoreTest.estimate (h : ScoreTest b a t J u l c b₀ m B L r) (he : 0 ≤ e)
    (hs : 0 < s) (hP : 0 ≤ P) (h₀ : c^2*d^2-(m*s+e)*d ≤ P) :
    c*d-(L*s+r*e) ≤ score (J*s) P (rootDen (a*s+t*e) P) := by
  have ha := h.pa
  have ht := h.pt
  have hB := h.pb
  have pr := h.pr
  have g₁ := mul_le_mul_of_nonneg_right h.rate (show 0 ≤ r*e^2 by positivity)
  have hh : 0 ≤ s*e := by positivity
  apply score_lower (a := a*s) (B := B*s+t*e) (by positivity) (le_add_of_nonneg_right
    (by positivity)) hP h.pc (by positivity) h₀
  · linarith only [mul_le_mul_of_nonneg_right h.sqrt1 hs.le,
      mul_le_mul_of_nonneg_right h.rate he,he]
  · linarith only [mul_le_mul_of_nonneg_right h.sqrt2 (sq_nonneg s),
      mul_le_mul_of_nonneg_right h.sqrt3 hh,g₁]
  · linarith only [mul_le_mul_of_nonneg_right h.den1 (sq_nonneg s),
      mul_le_mul_of_nonneg_right h.den2 (show 0 ≤ t*s*e by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h.quad1 (sq_nonneg s),
    mul_le_mul_of_nonneg_right h.quad2 hh,mul_le_mul_of_nonneg_right h.quad3 (sq_nonneg e)]

lemma ScoreTest.lower (h : ScoreTest b a t J u l c b₀ m B L r) (hu : H ⊆ X.powersetCard b)
    (he : 0 ≤ e) (hs : 0 < s)
    (hp : ∀ i ∈ X, degree H i ≤ u*s+e)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ l*s) :
    c*(H.card:ℝ)-(L*s+r*e) ≤
      score (J*s) (pairs H).card (rootDen (a*s+t*e) (pairs H).card) := by
  have hh := degree_tangent_sharp (t := b₀*s+e) hu hp hl (mul_nonneg h.pl hs.le)
  have g : (∑ i ∈ X, degree H i ^ 2) ≤
      (m*s+e)*H.card + (1-c^2)*(H.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(b₀*s+e)-((u*s+e)-l*s) by
      linarith only [he,mul_lt_mul_of_pos_right h.slope hs])
    linarith only [hh,
      mul_le_mul_of_nonneg_right h.second (show 0 ≤ s*(H.card:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right h.tangent (show 0 ≤ s^2*H.card by positivity),
      mul_le_mul_of_nonneg_right h.extra (show 0 ≤ s*e*H.card by positivity),
      mul_le_mul_of_nonneg_right h.cc (show 0 ≤ e*(H.card:ℝ)^2 by positivity)]
  apply h.estimate he hs (Nat.cast_nonneg _)
  linarith only [pairs_lower hu,g]

end Weighted
end Furedi.Small
