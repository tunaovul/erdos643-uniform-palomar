module

public import Erdos643Exact.ScaleFive

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lower and upper estimates for the disjoint-row test on a size interval. -/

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

variable {i₀ : ℕ} {I K R : ℝ}

lemma five_grid (hi₀ : 52 ≤ i₀) (h₁ : i₀+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard 5) (hc : F.card = bound X.card 5)
    (he : (X.card:ℝ)*s = X.card.choose 3) (hs : 0 < s)
    (hR : (X.card:ℝ)-3 ≤ R*X.card) (pR : 0 ≤ R)
    (hI : I ≤ (1-3/(i₀:ℝ))^2*5) (hK : R^3*((i₀:ℝ)+1) ≤ K*i₀) :
    (I*X.card*((X.card-1:ℕ):ℝ)*s ≤ ∑ w ∈ X, ∑ y ∈ X, ((col X 5 F w y).card:ℝ)) ∧
    ((X.card-3).choose 3:ℝ) ≤ K*((X.card-1:ℕ):ℝ)*s := by
  have ip : 52 ≤ (i₀:ℝ) := by exact_mod_cast hi₀
  have ih : (i₀:ℝ)+1 ≤ X.card := by exact_mod_cast h₁
  have p : (0:ℝ) < i₀ := by linarith
  constructor
  · apply score_entries (by decide) (by omega) hu hc he
    norm_num only [show 5-2=3 by decide,show 5-1=4 by decide,Nat.cast_ofNat,
      Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_sub (show 3 ≤ X.card by omega),
      Nat.cast_sub (show 4 ≤ X.card by omega),Nat.cast_one]
    have a : (1-3/(i₀:ℝ))*X.card ≤ (X.card:ℝ)-3 := by field_simp; linarith
    have b : (1-3/(i₀:ℝ))*(X.card-1:ℝ) ≤ (X.card:ℝ)-4 := by field_simp; linarith
    have d : 0 ≤ 1-3/(i₀:ℝ) := by field_simp; linarith
    have e : 0 < (X.card:ℝ)-1 := by linarith
    linarith only [mul_le_mul a b (by positivity) (by linarith),
      mul_le_mul_of_nonneg_right hI (show 0 ≤ (X.card:ℝ)*(X.card-1:ℝ) by positivity)]
  apply score_grid (by omega) (by omega) he hs (by simpa using hR)
  rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one]
  have d : R^3 ≤ K := by
    apply le_of_mul_le_mul_right _ p
    linarith only [hK,show 0 ≤ R^3 by positivity]
  linarith only [hK,mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr ih)]

end Weighted
end Furedi.Small
