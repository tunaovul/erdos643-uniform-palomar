module

public import Erdos643Exact.ExceptionalEmpty

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-dependent cutoff between the spectral and column estimates. -/

@[expose] public section

namespace Furedi.Small
open Spectral
variable {k n : ℕ}

def limit (k : ℕ) := 28*k^5/1000

def tailCheck (k : ℕ) : Prop :=
  let v := limit k
  let b := k-2
  let p := k-1
  let j := fastChoose (2*k-1) k
  28*k^2 ≤ v ∧ 100*v^2 ≤ 85*k^2*j ∧ 240*v ≤ k*j ∧
  6*p^2*(b*(b-1)) ≤ k*v ∧ 80*b^2*(b*(b-1)) ≤ 11*k*v ∧
  2*p^4*(b*(b-1)*(b-2)) ≤ k*v*(v-1)

theorem tail_table (hk : 10 ≤ k) (ht : k < 32) : tailCheck k := by
  interval_cases k <;> unfold tailCheck <;> decide +kernel

lemma limit_bounds (hk : 10 ≤ k) (ht : k < 32) (hn : n ≤ limit k) :
    100*(n:ℝ)^2 ≤ 85*(k:ℝ)^2*J k ∧ 240*(n:ℝ) ≤ k*J k := by
  have h := tail_table hk ht
  simp only [tailCheck,fastChoose_eq] at h
  unfold J
  exact_mod_cast And.intro
    ((Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hn 2)).trans h.2.1)
    ((Nat.mul_le_mul_left 240 hn).trans h.2.2.1)

lemma long_space (hk : 10 ≤ k) (hn : longEnd k < n) :
    3*k^2 ≤ n-1 ∧ 35*k ≤ n-1 ∧ 350 ≤ n-1 := by
  have h := Nat.mul_le_mul_left k hk
  rw [← pow_two] at h
  unfold longEnd at hn
  omega

lemma tail_space (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < n) :
    28*k^2 ≤ n-1 ∧ 280*k ≤ n-1 ∧ 2800 ≤ n-1 := by
  have h : 28*k^2 ≤ limit k := (tail_table hk ht).1
  have h' := Nat.mul_le_mul_left k hk
  rw [← pow_two] at h'
  omega

lemma choose_lower {r v : ℕ} (hr : 2 ≤ r) (hv : 2*r ≤ v) :
    v.choose 2 ≤ v.choose r := by
  induction r,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma D_linear (hk : 10 ≤ k) (hn : longEnd k < n) : 100*((n:ℝ)-1) ≤ D n k := by
  obtain ⟨_,hg,hv⟩ := long_space hk hn
  have h := choose_lower (r := k-1) (v := n-1-k) (by omega) (by omega)
  have e := Nat.choose_two_right (n-1-k)
  have h₁ := Nat.mul_le_mul_left (n-1-k) (show 300 ≤ n-1-k-1 by omega)
  have h₂ : 100*(n-1) ≤ (n-1-k).choose (k-1) := by omega
  rw [D,← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ n by omega)]
  exact_mod_cast h₂

end Furedi.Small
