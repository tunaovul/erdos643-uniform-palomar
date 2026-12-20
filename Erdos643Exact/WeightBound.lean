module

public import Erdos643Exact.WeightExpansion

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The normalised inequality (7.1) in Lemma 12. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi
variable {V : Type*} [DecidableEq V] {X : Finset V}
    {F H : Finset (Finset V)} {k h s c : ℕ} {x : V}

def gamma (k h : ℕ) : ℝ := Spectral.J k / cliqueSize k h

def codegreeTerm (v k q s : ℕ) : ℝ :=
  k.choose s * max 0 ((k.choose s : ℝ) / v.choose s - 1 / (q : ℝ))

def weightedSum (v k c q : ℕ) : ℝ :=
  ∑ j ∈ range k, (c-1).choose j * codegreeTerm v k q (j+1)

lemma cliqueSize_pos (hh : h < k) : 0 < cliqueSize k h :=
  Nat.choose_pos (by omega)

lemma codegree_lower (hk : k ≤ X.card) (hu : H ⊆ X.powersetCard k)
    (hq : 0 < H.card) (hs : s ≤ k) :
    (H.card : ℝ)^2 * codegreeTerm X.card k H.card s ≤
      (offDiag H (fun A T => (A ∩ T).card.choose s) : ℝ) := by
  have hp : (0 : ℝ) < X.card.choose s := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hq' : (0 : ℝ) < H.card := Nat.cast_pos.mpr hq
  unfold codegreeTerm
  rcases le_total ((k.choose s : ℝ) / X.card.choose s - 1 / H.card) 0 with he|he
  · rw [max_eq_left he, mul_zero, mul_zero]
    exact Nat.cast_nonneg _
  · rw [max_eq_right he]
    have hc := Nat.cast_le (α := ℝ) |>.mpr (codegree_cauchy hu s)
    push_cast at hc
    field_simp
    linarith only [hc]

lemma weighted_lower (hk : k ≤ X.card) (hc : 1 ≤ c) (hu : H ⊆ X.powersetCard k)
    (hq : 0 < H.card) :
    (H.card : ℝ)^2 * weightedSum X.card k c H.card ≤
      (offDiag H (fun A T => weight c (A ∩ T).card) : ℝ) := by
  rw [weightedSum, mul_sum, weight_expansion hc hu, Nat.cast_sum]
  apply sum_le_sum
  intro j hj
  rw [Nat.cast_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (codegree_lower hk hu hq (mem_range.mp hj)) (Nat.cast_nonneg _)

/-- Lemma 12. The sum is indexed by j = s−1. -/
theorem weighted_bound (hk : 1 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hq : 1 ≤ (outside F x).card)
    (hi : SmallInter (outside F x) h) (hh : h < k) :
    weightedSum (X.card-1) k (X.card-2*k) (outside F x).card ≤
      gamma k h * (missing X k F x).card / (outside F x).card := by
  have h₁ := weighted_lower (show k ≤ (X.erase x).card by rw [card_erase_of_mem hx]; omega)
    (show 1 ≤ X.card-2*k by omega) (outside_sub hu) hq
  rw [card_erase_of_mem hx] at h₁
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (weight_upper hk hn hx hu hf hi hh)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h₂
  have hp : (0 : ℝ) < cliqueSize k h := Nat.cast_pos.mpr (cliqueSize_pos hh)
  have hq' : (0 : ℝ) < (outside F x).card := Nat.cast_pos.mpr hq
  rw [gamma, Spectral.J]
  field_simp
  apply le_of_mul_le_mul_left _ hq'
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,h₂]

end Furedi
