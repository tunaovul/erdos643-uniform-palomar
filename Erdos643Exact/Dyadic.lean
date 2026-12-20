module

public import Erdos643Exact.MiddleGrowth
public import Mathlib.Data.Nat.Log

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Elementary dyadic bounds for the logarithmic comparison in §7. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {k b p : ℕ} {t : ℝ}

private lemma exp_index (hb : 10 ≤ b) :
    (4+3*b)*(2*b+1) ≤ 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ]
    nlinarith

lemma clog_index (hk : 300 ≤ k) :
    (4+3*Nat.clog 2 k)*(2*Nat.clog 2 k+1) ≤ 2*k := by
  let b := Nat.clog 2 k
  change (4+3*b)*(2*b+1) ≤ _
  by_cases h : 10 ≤ b
  · have hh : 2^(b-1) < k :=
      Nat.pow_lt_of_lt_clog (show b-1 < Nat.clog 2 k by change b-1 < b; omega)
    apply (exp_index h).trans
    calc
      _ = 2^(b-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by omega
  · have e := Nat.mul_le_mul (show 4+3*b ≤ 31 by omega) (show 2*b+1 ≤ 19 by omega)
    omega

lemma dyadic_poly (hk : 300 ≤ k) (hp : p ≤ 2*Nat.clog 2 k+1) :
    (16*(k:ℝ)^3)^p ≤ 2^(2*k) := by
  let b := Nat.clog 2 k
  have hb : (k:ℝ) ≤ 2^b := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k
  have h : 16*(k:ℝ)^3 ≤ 2^(4+3*b) := by
    rw [pow_add, Nat.mul_comm 3 b, pow_mul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hb 3)
      (by positivity) (by positivity)
  calc
    _ ≤ ((2:ℝ)^(4+3*b))^p := pow_le_pow_left₀ (by positivity) h _
    _ = (2:ℝ)^((4+3*b)*p) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num)
      ((Nat.mul_le_mul_left _ hp).trans (clog_index hk))

private lemma inverse_bernoulli {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    (1-p*x) * (1+x)^p ≤ 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_add,Nat.cast_one,pow_succ,mul_comm ((1+x)^p),← mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg x)]

private lemma exp_six (hp : 6 ≤ p) : 4*(2*p+2) ≤ 2^p := by
  induction p,hp using Nat.le_induction with
  | base => decide
  | succ p hp ih => rw [pow_succ]; omega

lemma dyadic_factor (ht : 10 < t) (hp : 5 ≤ p) (h : (2:ℝ)^p < 4*t) :
    (1+1/(t-2))^p ≤ 2 := by
  have h₁ : 0 < t-2 := by linarith
  rcases hp.eq_or_lt with e|e
  · subst p
    have hh : 1+1/(t-2) ≤ 9/8 := by
      field_simp
      linarith
    exact (pow_le_pow_left₀ (by positivity) hh _).trans (by norm_num)
  · have he : 4*(2*(p:ℝ)+2) ≤ 2^p := by exact_mod_cast exp_six e
    have h₂ : 1/2 ≤ 1 - p*(1/(t-2)) := by
      field_simp
      linarith
    have h₃ := inverse_bernoulli (show 0 ≤ 1/(t-2) by positivity) p
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (1+1/(t-2))^p by positivity)]

lemma dyadic_cover (ht : 10 < t) (ht' : t ≤ (k:ℝ)^2) :
    ∃ p : ℕ, 5 ≤ p ∧ p ≤ 2*Nat.clog 2 k+1 ∧ 2*t ≤ (2:ℝ)^p ∧ (1+1/(t-2))^p ≤ 2 := by
  classical
  let b := Nat.clog 2 k
  have hb : (k:ℝ) ≤ 2^b := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k
  have he : 2*t ≤ (2:ℝ)^(2*b+1) := by
    rw [pow_succ,Nat.mul_comm 2 b,pow_mul]
    linarith only [ht',pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hb 2]
  have hex : ∃ i : ℕ, 2*t ≤ (2:ℝ)^i := ⟨_,he⟩
  let p := Nat.find hex
  have hp : 2*t ≤ (2:ℝ)^p := Nat.find_spec hex
  have h₁ : 5 ≤ p := by
    by_contra! h
    have h' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show p ≤ 4 by omega)
    norm_num at h'
    linarith
  refine ⟨p,h₁,Nat.find_min' hex he,hp,dyadic_factor ht h₁ ?_⟩
  have h₂ : (2:ℝ)^(p-1) < 2*t :=
    lt_of_not_ge (Nat.find_min hex (show p-1 < p by omega))
  calc
    _ = (2:ℝ)^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    _ < _ := by linarith

end Furedi.Spectral
