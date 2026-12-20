module

public import Erdos643Exact.Classes

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Locating the centre under the four numerical hypotheses (5.1). -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k n : ℕ} {x y : V}

def threshold (n k : ℕ) := 4 * E n k / B n k

/-- The four inequalities of (5.1), with the factors n and 4 cleared. -/
structure LocationTests (n k : ℕ) : Prop where
  small : threshold n k < 1/3
  spread : (n : ℝ) * B n k * (threshold n k)^2 < 4 * (Lambda n k - E n k)
  separated : (n : ℝ) * Lambda n k <
    2 * ((n : ℝ)-2) * B n k * (1-threshold n k)^2
  total : (k : ℝ) * M n k < ((n : ℝ)-1) * B n k * (1-threshold n k)

lemma degree_outside (F : Finset (Finset V)) (x : V) :
    degree F x + (outside F x).card = F.card := by
  unfold degree outside
  rw [← Nat.cast_add, card_filter_add_card_filter_not]

lemma coeff_sub (hn : k+1 ≤ X.card) (F : Finset (Finset V)) (x y : V) :
    B X.card k * (coeff X k F x - coeff X k F y) = degree F x - degree F y := by
  rw [coeff, coeff, mul_sub, mul_div_cancel₀ _ (B_pos hn).ne',
    mul_div_cancel₀ _ (B_pos hn).ne', offset, offset]
  ring

lemma dichotomy_aux {t d : ℝ} (ht : 0 ≤ t) (ht' : t < 1/3)
    (hd : 2 * (d * (1-d)) ≤ t) : d ≤ t ∨ 1-t ≤ d := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2), mul_nonneg ht
    (show 0 ≤ 1-2*t by linarith only [ht'])]

lemma locate_degree (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (tests : LocationTests X.card k) :
    ∃ x ∈ X, ∀ i ∈ X.erase x, B X.card k * (1-threshold X.card k) ≤ degree F x - degree F i := by
  have hn' : k+1 ≤ X.card := by omega
  have hb := B_pos hn'
  have he := delta_le_E hk hn hu hf hc
  have hd := delta_nonneg X k F
  have ht : 0 ≤ threshold X.card k :=
    div_nonneg (mul_nonneg (by norm_num) (hd.trans he)) hb.le
  have dich : ∀ i ∈ X, ∀ j ∈ X,
      coeff X k F i - coeff X k F j ≤ threshold X.card k ∨
      1 - threshold X.card k ≤ coeff X k F i - coeff X k F j := by
    intro i hi j hj
    by_cases h : i = j
    · left; rwa [h, sub_self]
    have h' := (coeff_difference (by omega) hn' hu hi hj h).2
    apply dichotomy_aux ht tests.small
    rw [threshold, le_div_iff₀ hb]
    linarith only [h', he]
  have cn := coeff_norm_M (by omega) hn' hu hc
  have v₁ : X.card * (threshold X.card k)^2 < 4 * (∑ i ∈ X, (coeff X k F i)^2) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [tests.spread, cn, he]
  have v₂ : (X.card : ℝ) * (∑ i ∈ X, (coeff X k F i)^2) <
      2 * ((X.card : ℝ)-2) * (1-threshold X.card k)^2 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    have p := mul_le_mul_of_nonneg_left (show B X.card k * (∑ i ∈ X, (coeff X k F i)^2)
        ≤ Lambda X.card k by linarith only [cn, hd]) (Nat.cast_nonneg (α := ℝ) X.card)
    linarith only [tests.separated, p]
  rcases isolated_value (card_pos.mp (by omega)) (coeff_sum (by omega) hu) ht tests.small
      dich v₁ v₂ with ⟨x,hx,h⟩|⟨y,hy,h⟩
  · refine ⟨x,hx,fun i hi => ?_⟩
    rw [← coeff_sub hn']
    exact mul_le_mul_of_nonneg_left (h i hi) hb.le
  · exfalso
    have sum : ∑ _i ∈ X.erase y, B X.card k * (1-threshold X.card k) ≤
        ∑ i ∈ X.erase y, degree F i := by
      apply sum_le_sum
      intro i hi
      have p := mul_le_mul_of_nonneg_left (h i hi) hb.le
      rw [coeff_sub hn'] at p
      exact p.trans (sub_le_self _ (Nat.cast_nonneg _))
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hy,
      Nat.cast_sub (show 1 ≤ X.card by omega), Nat.cast_one, sum_erase_eq_sub hy, degree_sum hu,
      show (F.card : ℝ) = M X.card k by rw [hc,M]] at sum
    have hy' : 0 ≤ degree F y := Nat.cast_nonneg _
    linarith only [sum, hy', tests.total]

lemma floor_two (hn : 2*k+1 ≤ n) (hn' : n ≤ 3*k) : (n-1)/k = 2 := by
  apply Nat.div_eq_of_lt_le <;> omega

/-- Equation (5.2). -/
theorem locate_outside (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ 3*k)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (tests : LocationTests X.card k) :
    ∃ x ∈ X, ((outside F x).card : ℝ) ≤
      (2 * ((X.card : ℝ)-k) + 4 * ((X.card : ℝ)-1) * E X.card k) / X.card := by
  obtain ⟨x,hx,h⟩ := locate_degree hk hn hu hf hc tests
  have sum := sum_le_sum h
  have hm : (F.card : ℝ) = S X.card k + 2 := by
    rw [hc, ← M, M_eq, floor_two hn hn']
    norm_num
  rw [sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_erase_eq_sub hx,
    degree_sum hu, card_erase_of_mem hx, Nat.cast_sub (show 1 ≤ X.card by omega), Nat.cast_one,
    mul_sub (B X.card k), mul_one, threshold, mul_div_cancel₀ _ (B_pos (by omega)).ne',
    mul_sub _ (B X.card k), B_mul (by omega) (by omega), hm] at sum
  refine ⟨x,hx,?_⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (show 0 < X.card by omega))]
  have hout := degree_outside F x
  rw [hm] at hout
  linarith only [sum, congrArg (fun v : ℝ => v * X.card) hout]

end Furedi.Spectral
