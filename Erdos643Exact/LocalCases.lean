module

public import Erdos643Exact.ExceptionalSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Both parameter regimes in Step 1 of the local argument. -/

@[expose] public section

noncomputable section
namespace Furedi.Local
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {n k a : ℕ} {x : V}

lemma cube_space (hk : 32 ≤ k) (hn : k^3 < n) : 1000*k ≤ n-1 := by
  have h := cube_lower hk hn
  have h' := Nat.mul_le_mul_left (32*k) hk
  omega

lemma far_space (hk : 32 ≤ k) (hn : farLimit k ≤ n) :
    500*k*k < n-1 ∧ k^3 < n := by
  have h : 1000*k^3 ≤ k^7 := by
    rw [show k^7 = k^4 * k^3 by ring]
    exact Nat.mul_le_mul_right _ ((by decide : 1000 ≤ 32^4).trans (Nat.pow_le_pow_left hk 4))
  have h' : k*k ≤ k^3 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h₀ := Nat.pow_le_pow_left hk 3
  rw [Nat.mul_assoc]
  unfold farLimit at hn
  omega

lemma exceptional_aux (hk : 32 ≤ k) (hn : k^3 < X.card) (hx : x ∈ X)
    {b κ : ℝ} (hκ : 0 ≤ κ) (ht : 2 ≤ κ*(b-12/100))
    (hw : b * ((X.card-2).choose (k-2) : ℝ) ≤ weight (X.card-2*k) (k-1))
    (hm : κ * (missing X k F x).card ≤ 119/1000 * S X.card k) :
    ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card * S X.card k ≤
      κ * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card := by
  have h := cube_space hk hn
  have hp : 1000 * ((k-1 : ℕ) : ℝ) ≤ ((X.card-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1000*(k-1) ≤ X.card-1 by omega)
  apply exceptional_control (by omega) (by omega) hx hκ ht hw
  linarith only [mul_le_mul_of_nonneg_right hp (S_pos (show k ≤ X.card by omega)).le,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (X.card-1))]

private lemma single_weight_aux (hk : 32 ≤ k) (hn : k^3 < n)
    (ha : a*k*(k-2) ≤ n-1-1) :
    ((a:ℝ)-1) * ((n-2).choose (k-2) : ℝ) ≤ a * (weight (n-2*k) (k-1) : ℝ) := by
  have h := cube_space hk hn
  have e := single_weight (show 3 ≤ k by omega) (by omega) ha
  rwa [show n-1-1 = n-2 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)] at e

lemma exceptional_I (hk : 32 ≤ k) (hn : k^3 < X.card) (hx : x ∈ X)
    (hm : 1000 * ((missing X k F x).card : ℝ) ≤ S X.card k) :
    ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card * S X.card k ≤
      5/2 * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card := by
  refine exceptional_aux hk hn hx (by norm_num) (b := 31/32) (by norm_num) ?_ ?_
  · have h := cube_lower hk hn
    have h' := Nat.mul_sub (32*k) k 2
    have e := single_weight_aux hk hn (show 32*k*(k-2) ≤ X.card-1-1 by omega)
    norm_num at e
    linarith only [e]
  · linarith only [hm,Nat.cast_nonneg (α := ℝ) (missing X k F x).card]

lemma exceptional_II (hk : 32 ≤ k) (hn : farLimit k ≤ X.card) (hx : x ∈ X)
    (hm : 20 * (k:ℝ) * (missing X k F x).card ≤ 33 * S X.card k) :
    ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card * S X.card k ≤
      23/10 * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card := by
  obtain ⟨hv,hn'⟩ := far_space hk hn
  refine exceptional_aux hk hn' hx (by norm_num) (b := 499/500) (by norm_num) ?_ ?_
  · have e := single_weight_aux hk hn'
      ((Nat.mul_le_mul_left (500*k) (Nat.sub_le k 2)).trans (show 500*k*k ≤ X.card-1-1 by omega))
    norm_num at e
    linarith only [e]
  · have h : (32:ℝ) ≤ k := by exact_mod_cast hk
    have h₀ := Nat.cast_nonneg (α := ℝ) (missing X k F x).card
    linarith only [hm,h₀,mul_le_mul_of_nonneg_right h h₀]

end Furedi.Local
