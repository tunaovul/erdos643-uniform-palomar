module

public import Erdos643Exact.NearSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The tests (5.1) and the improved bound on q for k ≥ 32. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)} {n k : ℕ}

lemma near_Lambda (hk : 32 ≤ k) (hn : 2*k+1 ≤ n) (hn' : n ≤ 3*k) :
    2 * N n k ≤ 9 * Lambda n k ∧ 4 * Lambda n k ≤ N n k := by
  have hn₀ : (65 : ℝ) ≤ n := by exact_mod_cast (show 65 ≤ n by omega)
  have h := near_N_large hk (by omega) hn'
  have hp := N_pos (show k ≤ n by omega)
  have hs := near_S_bounds (by omega) (by omega) hn'
  have hm : M n k = S n k + 2 := by rw [M_eq, floor_two hn hn']; norm_num
  have hl : 0 ≤ 3*M n k - N n k := by linarith
  have hu : 0 ≤ 2*N n k - 3*M n k := by linarith
  unfold Lambda
  constructor <;> field_simp
  · linarith only [mul_nonneg hl hu]
  · linarith only [sq_nonneg (N n k - 2*M n k)]

lemma near_tests (hk : 32 ≤ k) (hn : 2*k+1 ≤ n) (hn' : n ≤ 3*k) (he : 0 ≤ E n k) :
    LocationTests n k := by
  have hn₀ : (65 : ℝ) ≤ n := by exact_mod_cast (show 65 ≤ n by omega)
  have hnk : 2*(k : ℝ)+1 ≤ n := by exact_mod_cast hn
  have hp := N_pos (show k ≤ n by omega)
  have hb := B_pos (show k+1 ≤ n by omega)
  obtain ⟨h₁,h₂⟩ := near_B_bounds (by omega) (by omega) hn'
  obtain ⟨hl,hu⟩ := near_Lambda hk hn hn'
  have ht : 0 ≤ threshold n k := div_nonneg (by positivity) hb.le
  have ht' : B n k * threshold n k = 4 * E n k := mul_div_cancel₀ _ hb.ne'
  have small : (n : ℝ)^2 * threshold n k < 1 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [near_E_small hk hn hn', congrArg (fun a : ℝ => n^2 * a) ht']
  have hnt : (n : ℝ) * threshold n k ≤ 1/64 := by
    linarith only [small, mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ n by linarith)
      (mul_nonneg (Nat.cast_nonneg n) ht)]
  have ht1 : threshold n k ≤ 1/64 := by
    linarith only [hnt, mul_le_mul_of_nonneg_right hn₀ ht]
  have p := mul_le_mul_of_nonneg_right hnt hb.le
  have p' := mul_le_mul_of_nonneg_right ht1 hb.le
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have hsq : (n : ℝ) * threshold n k ^ 2 ≤ 1/64 := by
      linarith only [hnt, mul_le_mul_of_nonneg_right (show threshold n k ≤ 1 by linarith)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht)]
    linarith only [mul_le_mul_of_nonneg_right hsq hb.le, p', ht', hl, h₂, hp]
  · have hsq : 9/10 ≤ (1-threshold n k)^2 := by nlinarith [sq_nonneg (threshold n k)]
    have he' := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) hb.le)
    have h3 := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)
    linarith only [he', h3, mul_le_mul_of_nonneg_right hn₀ hb.le, hb,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]
  · have hm : M n k = S n k + 2 := by rw [M_eq, floor_two hn hn']; norm_num
    rw [hm, mul_sub, B_mul (by omega) (by omega)]
    have hs := (near_S_bounds (by omega) (by omega) hn').1
    have h3 := mul_le_mul_of_nonneg_right hnk (S_pos (show k ≤ n by omega)).le
    linarith only [hs, h3, hnk, p, ht', he, h₂, congrArg (fun a : ℝ => a * threshold n k)
      (B_mul (show 1 ≤ k by omega) (show k+1 ≤ n by omega)), near_N_large hk (by omega) hn']

private lemma improve_arith {q : ℝ} (hk : 32 ≤ k) (hn : 2*k+1 ≤ n) (hn' : n ≤ 3*k)
    (he : 0 ≤ E n k) (hq : 2 ≤ q)
    (h₁ : q ≤ (2 * ((n : ℝ)-k) + 4 * ((n : ℝ)-1) * E n k) / n)
    (h₂ : (2*q-2) - (2*q-2)^2 * (n / N n k) ≤ E n k) :
    q ≤ 1 + 5/9 * E n k := by
  have hn₀ : (65 : ℝ) ≤ n := by exact_mod_cast (show 65 ≤ n by omega)
  have hp := N_pos (show k ≤ n by omega)
  have h := near_N_large hk (by omega) hn'
  have hs := (near_E_small hk hn hn').trans_le (near_B_bounds (by omega) (by omega) hn').2
  have ht : 64 * (4 * E n k * n) ≤ N n k := by
    linarith only [hs, mul_le_mul_of_nonneg_right hn₀ (show 0 ≤ E n k * n by positivity),
      mul_nonneg he (Nat.cast_nonneg (α := ℝ) n)]
  rw [le_div_iff₀ (show (0 : ℝ) < n by linarith)] at h₁
  have herr : (2*q-2) * (n / N n k) ≤ 1/10 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith only [h₁,h,ht,he,hp,Nat.cast_nonneg (α := ℝ) k]
  linarith only [h₂,mul_le_mul_of_nonneg_left herr (show 0 ≤ 2*q-2 by linarith)]

theorem near_location (hk : 32 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ 3*k)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k) :
    ∃ x ∈ X, ((outside F x).card : ℝ) ≤ 1 + 5/9 * E X.card k := by
  have he := (delta_nonneg X k F).trans (delta_le_E (by omega) hn hu hf hc)
  obtain ⟨x,hx,h⟩ := locate_outside (by omega) hn hn' hu hf hc (near_tests hk hn hn' he)
  have ho := outside_eq (by omega) hx hu hc
  rw [floor_two hn hn'] at ho
  exact ⟨x,hx, improve_arith hk hn hn' he (by exact_mod_cast
    (show 2 ≤ (outside F x).card by omega)) h (improve_outside (by omega) hn hn' hu hf hc hx)⟩

end Furedi.Spectral
