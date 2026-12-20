module

public import Erdos643Exact.JointFive

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exact column count and interval estimate on disjoint pairs. -/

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

variable {I K : ℝ} {i₀ j₀ : ℕ}

lemma score_entries (hk : 4 ≤ k) (hn : k ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hc : F.card = bound X.card k)
    (he : (X.card:ℝ)*s = X.card.choose (k-2))
    (hI : I*X.card*((X.card-1:ℕ):ℝ) ≤ ((X.card-(k-2):ℕ):ℝ)*((X.card-(k-1):ℕ):ℝ)*k) :
    I*X.card*((X.card-1:ℕ):ℝ)*s ≤ ∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card:ℝ) := by
  have h₁ := Nat.choose_succ_right_eq X.card (k-1)
  have h₂ := Nat.choose_succ_right_eq X.card (k-2)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h₁
  rw [show k-2+1=k-1 by omega] at h₂
  have h₃ : X.card * (X.card-1).choose (k-1) = X.card.choose k * k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ X.card by omega),
      Nat.sub_add_cancel (show 1 ≤ k by omega)] using Nat.add_one_mul_choose_eq (X.card-1) (k-1)
  have h : X.card * ((X.card-1).choose (k-1)*k*(k-1)) =
      X.card.choose (k-2) * (X.card-(k-2)) * (X.card-(k-1)) * k := by
    rw [← mul_assoc,← mul_assoc,h₃]
    rw [h₁,← h₂]; ring
  have g : (X.card-1).choose (k-1) ≤ F.card := by rw [hc,bound]; exact Nat.le_add_right ..
  have d := h.ge.trans (Nat.mul_le_mul_left X.card (Nat.mul_le_mul_right (k-1) (Nat.mul_le_mul_right k g)))
  have m := Nat.cast_le (α := ℝ) |>.mpr d
  simp only [Nat.cast_mul,← he] at m
  simp_rw [← Nat.cast_sum]
  rw [total_col hu,Nat.cast_mul,Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X.card by exact_mod_cast (show 0 < X.card by omega))
  have hs : 0 ≤ (X.card:ℝ)*s := by rw [he]; positivity
  linarith only [m,mul_le_mul_of_nonneg_right hI hs]

lemma score_grid {b : ℕ} {R : ℝ} (hn : 1 < n) (hb : b ≤ n)
    (he : (n:ℝ)*s = n.choose b) (hs : 0 < s)
    (hR : ((n:ℝ)-b) ≤ R*n) (hK : R^b*n ≤ K*((n-1:ℕ):ℝ)) :
    ((n-b).choose b:ℝ) ≤ K*((n-1:ℕ):ℝ)*s := by
  apply (binom_upper hb (by omega) hR (le_refl _)).trans
  rw [← he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hK hs.le

end Weighted
end Furedi.Small
