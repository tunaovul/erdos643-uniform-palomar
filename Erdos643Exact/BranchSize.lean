module

public import Erdos643Exact.Branch

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A geometric majorant of the recursion, uniform in the link size. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k i c : ℕ} {t : ℝ}

lemma geometric_weight (hc : k ≤ c) (hi : 2 ≤ i) (ht : 0 ≤ t)
    (hp : ((k-1 : ℕ) : ℝ) ≤ t * (c+1)) :
    ((k-1).choose (i-1) : ℝ) ≤ t^(i-1) * weight c i := by
  rw [weight,Nat.choose_symm_of_eq_add (n := c+i-1) (a := c) (b := i-1) (by omega)]
  apply le_trans (fraction_choose (show k-1 ≤ c+i-1 by omega) (by omega))
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (Nat.cast_nonneg _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (show 0 < c+i-1 by omega))]
  exact hp.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show c+1 ≤ c+i-1 by omega)) ht)

lemma geometric_heavy (hc : k ≤ X.card-2*k) (hi : 2 ≤ i) (hik : i ≤ k)
    (ht : 0 ≤ t) (hp : ((k-1 : ℕ) : ℝ) ≤ t * (((X.card-2*k : ℕ) : ℝ)+1)) :
    ((heavy X k F x i).card : ℝ) ≤ 2 * t^(i-1) * (missing X k F x).card := by
  have hw : 0 < weight (X.card-2*k) i := Nat.choose_pos (by omega)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hw)
  have h := Nat.cast_le (α := ℝ) |>.mpr
    (heavy_bound (F := F) (x := x) (X := X) (show 1 ≤ i by omega) hik)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h,mul_le_mul_of_nonneg_left (geometric_weight hc hi ht hp)
    (Nat.cast_nonneg (α := ℝ) (missing X k F x).card)]

lemma geometric_branch (hc : k ≤ X.card-2*k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hi : 2 ≤ i) (hik : i ≤ k) (ht : 0 ≤ t)
    (hp : ((k-1 : ℕ) : ℝ) ≤ t * (((X.card-2*k : ℕ) : ℝ)+1))
    (hkt : (k:ℝ) * t ≤ 1/21) :
    (maxThrough (outside F x) i : ℝ) ≤ 1 + 21/10 * t^(i-1) * (missing X k F x).card := by
  let H := outside F x
  let m : ℝ := (missing X k F x).card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  suffices h : ((maxThrough H i - 1 : ℕ) : ℝ) ≤ 21/10 * t^(i-1) * m by
    have e : (maxThrough H i : ℝ) ≤ 1 + ((maxThrough H i - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show maxThrough H i ≤ 1 + (maxThrough H i - 1) by omega)
    exact e.trans (add_le_add_right h _)
  induction hik using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_eq_zero_of_le (maxThrough_full (outside_sub hu)),Nat.cast_zero]
    positivity
  | of_succ a ha ih =>
    have h := maxThrough_step (by omega) hx hu hf (show 1 ≤ a by omega) ha
    have e : maxThrough H a - 1 ≤
        (heavy X k F x a).card + k * (maxThrough H (a+1) - 1) := by
      have e' := Nat.mul_le_mul_right (maxThrough H (a+1)-1) (Nat.sub_le k a)
      unfold H at *
      omega
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr e
    rw [Nat.cast_add,Nat.cast_mul] at h₁
    have h₂ := geometric_heavy (F := F) (x := x) hc hi (Nat.le_of_succ_le ha) ht hp
    have h₃ := ih (by omega)
    rw [Nat.add_sub_cancel,show a = a-1+1 by omega,pow_succ] at h₃
    change ((heavy X k F x a).card : ℝ) ≤ 2 * t^(a-1) * m at h₂
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h₃
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hkt (show 0 ≤ t^(a-1) * m by positivity)]

end Furedi.Local
