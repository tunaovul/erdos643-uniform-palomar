module

public import Erdos643Exact.ScoreSum

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The adjusted moment inequality with a disjoint-row ratio K. -/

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

lemma score_bound (hr : ScoreTest (k-2) a t J u l c b₀ m B L r)
    (hg : 0 ≤ g) (hp : ∀ w ∈ X, 0 ≤ f w) (h₃ : (∑ i ∈ X, f i) ≤ 1)
    (hl : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X k F w y) i ≤ u*s+extra g s f w y)
    (hp' : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, ∀ j ∈ X, j ≠ i →
      degree ((col X k F w y).filter (i ∈ ·)) j ≤ l*s)
    (hs : 0 < s)
    (hn : 2 ≤ X.card) (hk : 4 ≤ k) (hf : Admissible F)
    (he : (X.card:ℝ)*s = X.card.choose (k-2))
    (hI : I*X.card*((X.card-1:ℕ):ℝ)*s ≤ ∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card:ℝ))
    (hK : ((X.card-(k-2)).choose (k-2):ℝ) ≤ K*((X.card-1:ℕ):ℝ)*s)
    (hl' : ∀ W, Valid X k F W (a*s) t → ∀ y z, y ≠ z →
      (∑ w ∈ X, joint X k F W w y z) ≤ Y)
    (h : 2*r*g < (c*I-L-K/J-J*Y)*((X.card-1:ℕ):ℝ)) : False := by
  have hj := hr.pj
  have hv := score_valid hr hg hp hl hs
  have h₁ := score_sum hr hg hp h₃ hl hp' hs (by omega)
  have h₂ := score_upper hk hf hv (mul_pos hj hs) (hl' _ hv)
  rw [← he] at h₂
  have hn' : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hh : (X.card:ℝ)*s*(X.card-(k-2)).choose (k-2)/(J*s) ≤
      K/J*X.card*((X.card-1:ℕ):ℝ)*s := by
    field_simp
    linarith only [hK]
  have g := h₁.trans h₂
  linarith only [g,hh,mul_lt_mul_of_pos_right h (mul_pos hn' hs),
    mul_le_mul_of_nonneg_left hI hr.pc.le]

end Weighted
end Furedi.Small
