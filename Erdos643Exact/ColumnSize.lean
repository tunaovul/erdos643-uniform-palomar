module

public import Erdos643Exact.ColumnCount

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Numerical bounds for the weighted count beyond the limit in Proposition 10. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {w y z : V} {s : ℝ}

variable {n : ℕ}

lemma scale_two (hk : 4 ≤ k) (hn : k ≤ n) (he : (n:ℝ)*s = n.choose (k-2)) :
    ((n-1:ℕ):ℝ) * ((n-2).choose (k-4) : ℝ) ≤ (k:ℝ)^2 * s := by
  have e := Nat.add_one_mul_choose_eq (n-1) (k-3)
  have f := Nat.add_one_mul_choose_eq (n-2) (k-4)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega),show k-3+1=k-2 by omega] at e
  rw [show n-2+1=n-1 by omega,show k-4+1=k-3 by omega] at f
  have h : n*((n-1)*(n-2).choose (k-4)) ≤ k^2 * n.choose (k-2) := by
    rw [f,← mul_assoc,e,sq,mul_comm (k*k),mul_assoc]
    gcongr <;> omega
  have h' : (n:ℝ)*(((n-1:ℕ):ℝ)*(n-2).choose (k-4)) ≤ (k:ℝ)^2*n.choose (k-2) := by
    exact_mod_cast h
  rw [← he] at h'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
  linarith only [h']

lemma scale_terms (hk : 32 ≤ k) (hn : farLimit k ≤ n) (hs : 0 < s)
    (he : (n:ℝ)*s = n.choose (k-2)) :
    100 * ((n-2).choose (k-4) : ℝ) * ((k-2 : ℕ) : ℝ)^2 ≤ (k:ℝ)*s/4 ∧
      (n:ℝ)*(((k:ℝ)^2 * (n-2).choose (k-4))/(2*s))^2 ≤ k/2 := by
  have hv := Local.far_space_strong hk hn
  have h₀ := Nat.mul_le_mul_left k hk
  rw [← sq] at h₀
  have hv' : 3*k^7 ≤ 4*(n-1) := by
    have h := Nat.pow_le_pow_left hk 7
    unfold farLimit at hn
    omega
  have h₁ : (3:ℝ)*(k:ℝ)^7 ≤ 4*((n-1:ℕ):ℝ) := by exact_mod_cast hv'
  have h₂ : 2*(n:ℝ) ≤ 3*((n-1:ℕ):ℝ) := by exact_mod_cast (show 2*n ≤ 3*(n-1) by omega)
  have h₃ : 400*(k:ℝ)^3 ≤ ((n-1:ℕ):ℝ) := by
    have e : 1000*k^3 ≤ k^7 := by
      rw [show k^7=k^4*k^3 by ring]
      exact Nat.mul_le_mul_right _ ((by decide : 1000 ≤ 32^4).trans (Nat.pow_le_pow_left hk 4))
    exact_mod_cast (show 400*k^3 ≤ n-1 by omega)
  have v : (0:ℝ) < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have h := scale_two (by omega) (by omega) he
  constructor
  · apply le_of_mul_le_mul_left _ v
    have e : ((k-2:ℕ):ℝ)^2 ≤ (k:ℝ)^2 := by gcongr; omega
    linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (k:ℝ)*s by positivity),
      mul_le_mul h e (by positivity) (by positivity)]
  · rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos v)
    have g := pow_le_pow_left₀ (by positivity) h 2
    have hh := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (k:ℝ)*((n-1:ℕ):ℝ)*s^2 by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (k:ℝ)^8*s^2 by positivity),
      mul_le_mul_of_nonneg_left g (show 0 ≤ (n:ℝ)*(k:ℝ)^4 by positivity)]

lemma large_column (hk : 32 ≤ k) (hn : farLimit k ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hs : 0 < s)
    (he : (X.card:ℝ)*s = X.card.choose (k-2)) :
    ∃ w ∈ X, ∃ y ∈ X, ∃ i ∈ X, (k:ℝ)*s/4 < degree (col X k F w y) i := by
  by_contra! hp
  obtain ⟨a,b⟩ := scale_terms hk hn hs he
  have h := column_lower (by omega) hs a hp
  have h' := column_upper (by omega) hf hs b
  have hv := Local.far_space_strong hk hn
  have h₀ := Nat.mul_le_mul_left k hk
  rw [← sq] at h₀
  have g := entries (by omega) (by omega) hu hc he
  have e : (32:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 3/5 * k * (X.card:ℝ)^2 * s ≤ mass X k F s := by
    linarith only [h,g,mul_le_mul_of_nonneg_right e (show 0 ≤ (X.card:ℝ)^2*s by positivity),
      show 0 ≤ (X.card:ℝ)^2*s by positivity]
  have h₂ : 4*(1+5/2*k) < (3/5*(k:ℝ))^2 := by nlinarith
  rw [← he] at h'
  have hh : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  linarith only [h',pow_le_pow_left₀ (by positivity) h₁ 2,
    mul_lt_mul_of_pos_right h₂ (show 0 < (X.card:ℝ)^4*s^2 by positivity)]

end Furedi.Columns
