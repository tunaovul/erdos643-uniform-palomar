module

public import Erdos643Exact.Dyadic

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The final numerical contradiction in Proposition 13 for k ≥ 300. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral
variable {n k h p d : ℕ}

lemma Theta_refined (hk : 1 ≤ k) (hn : 3*k ≤ n) (hn' : n ≤ k^3)
    (ht : 2 < tau n k) :
    Theta n k ≤ (k:ℝ)^2 * (1+1/(tau n k-2))^k := by
  let a := 1 + 1/(tau n k-2)
  have ht' : 0 < tau n k-2 := by linarith
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have h : S n k ≤ a^(k-1) * D n k := by
    apply compare_choose (by linarith : 0 ≤ a)
    intro i hi
    have h₁ : n-1-i = k + (n-1-k-i) := by omega
    have h₂ : (tau n k-2) * k ≤ ((n-1-k-i : ℕ) : ℝ) := by
      have e : tau n k * k = n := div_mul_cancel₀ _ hp.ne'
      have h : (n : ℝ) ≤ ((n-1-k-i : ℕ) : ℝ) + 2*k := by
        exact_mod_cast (show n ≤ n-1-k-i+2*k by omega)
      linarith
    rw [h₁, Nat.cast_add]
    unfold a
    field_simp
    linarith only [h₂]
  rw [Theta_formula hk (by omega)]
  have hd := D_pos (show 2*k ≤ n by omega)
  apply mul_le_mul (by linarith only [tau_cube hk hn'])
    (((div_le_iff₀ hd).mpr h).trans (pow_le_pow_right₀ ha (Nat.sub_le k 1)))
  · exact div_nonneg (S_pos (by omega)).le hd.le
  · exact sq_nonneg _

lemma pow_le_choose {a b : ℕ} (he : 4*b ≤ a) : 4^b ≤ a.choose b := by
  have h : ∀ i ≤ b, 4^i * b.choose i ≤ a.choose i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
      rw [Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq, pow_succ]
      calc
        _ = (4^i * b.choose i) * (4*(b-i)) := by ring
        _ ≤ _ := Nat.mul_le_mul (ih (by omega)) (by omega)
  simpa using h b le_rfl

lemma clique_four (hh : h < k) (hd : 4*(k-h) ≤ k) :
    (4:ℝ)^(k-h) ≤ 4 * cliqueSize k h := by
  have hlow := (pow_le_choose (show 4*(k-h-1) ≤ k-1+(k-h-1) by omega)).trans
    (clique_choose hh (by omega))
  have e : 4^(k-h) ≤ 4 * cliqueSize k h := by
    calc
      _ = 4 * 4^(k-h-1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := Nat.mul_le_mul_left _ hlow
  exact_mod_cast e

private lemma dyadic_contra {a t : ℝ} (hk : 300 ≤ k)
    (hp : p ≤ 2*Nat.clog 2 k+1) (ht : 0 < t) (ht' : 2*t ≤ (2:ℝ)^p)
    (ha : 0 ≤ a) (ha' : a^p ≤ 2)
    (low : (3:ℝ)^k < (2*t)^d) (high : (4:ℝ)^d ≤ 16*(k:ℝ)^3 * a^k) : False := by
  have h₁ : (2:ℝ)^(3*k) < (4^d:ℝ)^p := by
    calc
      _ = ((2:ℝ)^3)^k := pow_mul ..
      _ ≤ ((3:ℝ)^2)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((3:ℝ)^k)^2 := by rw [← pow_mul,Nat.mul_comm, pow_mul]
      _ < (((2:ℝ)^p)^d)^2 := pow_lt_pow_left₀
        (low.trans_le (pow_le_pow_left₀ (by positivity) ht' _)) (by positivity) (by decide)
      _ = _ := by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 1
        ring
  have h₂ : (4^d:ℝ)^p ≤ 2^(3*k) := by
    calc
      _ ≤ (16*(k:ℝ)^3 * a^k)^p := pow_le_pow_left₀ (by positivity) high _
      _ = (16*(k:ℝ)^3)^p * (a^p)^k := by rw [mul_pow, ← pow_mul, Nat.mul_comm k p, pow_mul]
      _ ≤ (2:ℝ)^(2*k) * 2^k := mul_le_mul (dyadic_poly hk hp)
        (pow_le_pow_left₀ (by positivity) ha' _) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, show 2*k+k = 3*k by omega]
  exact h₁.not_ge h₂

theorem middle_test_large (hk : 300 ≤ k) (hn : 3*k+2 ≤ n) (hn' : n ≤ k^3) :
    MiddleTest n k := by
  rcases le_or_gt (tau n k) 10 with ht|ht
  · exact middle_ten hk hn hn' ht
  intro h hl hh hw hu
  have hu := relax_clique (by omega) (by omega) hu
  let a := 1 + 1/(tau n k-2)
  have ha : 0 ≤ a := by
    have : 0 < tau n k-2 := by linarith
    unfold a
    positivity
  have hab : a*3 ≤ 18/5 := by
    have : 0 < tau n k-2 := by linarith
    unfold a
    field_simp
    linarith
  have he := Theta_refined (by omega) (by omega) hn' (by linarith only [ht])
  have he' := power_distance hk (by omega) hl hh hw ha (by norm_num) hab he
  obtain ⟨p,_,hp,hp',ha'⟩ := dyadic_cover ht (tau_cube (by omega) hn')
  apply dyadic_contra hk hp (by linarith : 0 < tau n k) hp' ha ha' he'
  have hd := quarter_excluded hk (by omega) hn' hh hu
  have hc := clique_four hh hd
  have e := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(k+1:ℝ) by positivity)
  have hkp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  change (4:ℝ)^(k-h) ≤ 16*(k:ℝ)^3 * (1+1/(tau n k-2))^k
  linarith only [hc,hu,e,mul_le_mul_of_nonneg_right hkp
    (mul_nonneg (sq_nonneg (k:ℝ)) (pow_nonneg ha k))]

end Furedi.Spectral
