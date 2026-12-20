module

public import Erdos643Exact.Location

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Entries of the projection onto the constant and point components, for (5.3). -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral
variable {V : Type*} [DecidableEq V] {X A T : Finset V} {F : Finset (Finset V)}
    {n k : ℕ} {x : V}

def kernel (n k : ℕ) (A T : Finset V) : ℝ :=
  1 / N n k + (((A ∩ T).card : ℝ) - k * (k : ℝ) / n) / B n k

lemma kernel_bound (hk : 1 ≤ k) (hn : 2*k ≤ n) (ha : A.card = k) (T : Finset V) :
    |kernel n k A T| ≤ n / N n k := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn₂ : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hs := S_mul hk (show k ≤ n by omega)
  have hb := B_mul hk (show k+1 ≤ n by omega)
  have hb' := B_pos (show k+1 ≤ n by omega)
  have hN := N_pos (show k ≤ n by omega)
  have eq : (1 : ℝ) / N n k + ((k : ℝ) - k * (k : ℝ) / n) / B n k = n / N n k := by
    field_simp
    linarith only [congrArg (fun v : ℝ => v * n) hb,
      congrArg (fun v : ℝ => v * ((n : ℝ)-k)) hs]
  have hc : ((A ∩ T).card : ℝ) ≤ k := Nat.cast_le.mpr
    ((card_le_card inter_subset_left).trans_eq ha)
  have hc' : (0 : ℝ) ≤ (A ∩ T).card := Nat.cast_nonneg _
  have h₀ : 2 * (k * (k : ℝ) / n) ≤ k := by
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith only [mul_le_mul_of_nonneg_left hn₂ (Nat.cast_nonneg (α := ℝ) k)]
  have h₁ : |((A ∩ T).card : ℝ) - k * (k : ℝ) / n| ≤ k - k * (k : ℝ) / n := by
    rw [abs_le]
    constructor <;> linarith
  rw [← eq, kernel]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_one, abs_of_pos hN, abs_div, abs_of_pos hb']
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h₁ hb'.le)

lemma sum_inter_card (F : Finset (Finset V)) (A : Finset V) :
    ∑ T ∈ F, ((A ∩ T).card : ℝ) = ∑ i ∈ A, degree F i := by
  have h : ∀ T : Finset V, ((A ∩ T).card : ℝ) =
      ∑ i ∈ A, (if i ∈ T then (1 : ℝ) else 0) := by
    intro T
    simp
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl

lemma sum_kernel (ha : A.card = k) (X : Finset V) (F : Finset (Finset V)) :
    ∑ T ∈ F, kernel X.card k A T = avg X k F + pointSum (coeff X k F) A := by
  unfold kernel avg pointSum coeff offset
  rw [sum_add_distrib, sum_const, ← sum_div, sum_sub_distrib, sum_const, sum_inter_card,
    ← sum_div, sum_sub_distrib, sum_const, ha]
  simp only [nsmul_eq_mul]
  ring

lemma star_degree (hk : 2 ≤ k) (hn : k ≤ X.card) (hx : x ∈ X) {i : V} (hi : i ∈ X) :
    degree (star X k x) i - k * ((star X k x).card : ℝ) / X.card =
      B X.card k * ((if i = x then (1 : ℝ) else 0) - 1 / X.card) := by
  have e : ((X.card : ℝ)-1) * B X.card k = ((X.card : ℝ)-k) * S X.card k := by
    rcases hn.eq_or_lt with h|h
    · have hb : B X.card k = 0 := by
        rw [B, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hb, h, sub_self, mul_zero, zero_mul]
    · exact B_mul (by omega) h
  rw [degree, star_filter_card hk hn hx hi, card_star hx (by omega)]
  change _ - k * S X.card k / X.card = _
  have hn' : (0 : ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  split_ifs <;> field_simp <;> linarith only [e]

lemma kernel_star (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hx : x ∈ X) (ha : A ∈ X.powersetCard k) :
    ∑ T ∈ star X k x, kernel X.card k A T = ind (star X k x) A := by
  obtain ⟨sa, ca⟩ := mem_powersetCard.mp ha
  have h₁ : avg X k (star X k x) = (k : ℝ) / X.card := by
    rw [avg, card_star hx (by omega)]
    change S X.card k / _ = _
    apply (div_eq_div_iff (N_pos (show k ≤ X.card by omega)).ne'
      (Nat.cast_ne_zero.mpr (by omega))).mpr
    linarith only [S_mul (show 1 ≤ k by omega) (show k ≤ X.card by omega)]
  have h₂ : ∀ i ∈ A, coeff X k (star X k x) i =
      (if i = x then (1 : ℝ) else 0) - 1 / X.card := by
    intro i hi
    rw [coeff, offset, star_degree hk (by omega) hx (sa hi), mul_div_cancel_left₀ _
      (B_pos hn).ne']
  rw [sum_kernel ca, h₁, pointSum, sum_congr rfl h₂, sum_sub_distrib, sum_const,
    nsmul_eq_mul, ca, ind]
  simp [sa, ca, div_eq_mul_inv, eq_comm]

end Furedi.Spectral
