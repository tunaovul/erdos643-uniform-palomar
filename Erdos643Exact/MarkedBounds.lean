module

public import Erdos643Exact.Marked

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Moment estimates under a bound on joint contributions. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma marked_upper (hk : 4 ≤ k) (hf : Admissible F) (hs : 0 < s)
    (hle : ∀ y z, y ≠ z → (∑ w ∈ X, joint X k F s w y z) ≤ 3) :
    (massSum X k F s)^2 ≤ (X.card.choose (k-2) : ℝ)^2 *
      (4 * (X.card:ℝ)^2 * (1+3)) := by
  have h : (∑ y ∈ X, ∑ z ∈ X, ∑ w ∈ X, joint X k F s w y z) ≤
      (X.card:ℝ)^2 * (1+3) := by
    rw [sq,mul_assoc]
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    rw [← add_sum_erase _ _ hy,mul_add,mul_one]
    apply add_le_add
    · simpa using (sum_le_card_nsmul X _ 1 fun w _ => joint_one hs X k F w y y)
    · have h₁ := sum_le_card_nsmul (X.erase y) _ _ fun z hz =>
        hle y z (Ne.symm (mem_erase.mp hz).1)
      rw [nsmul_eq_mul] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (erase_subset ..))) (by positivity))
  let f := mark X k F s
  unfold massSum
  apply le_trans (sq_sum_le_card_mul_sum_sq ..)
  rw [show (grid X k).card = (X.card.choose (k-2))^2 by
    simp [grid, sq],Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans (sum_le_sum (s := grid X k) fun t _ => mark_sq hk hf hs X t)
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  rw [sum_comm]
  have e : ∀ w, (∑ t ∈ grid X k, ∑ y ∈ X, ∑ z ∈ X, f t w y * f t w z) =
      ∑ y ∈ X, ∑ z ∈ X, joint X k F s w y z := by
    intro w
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  change (∑ w ∈ X, ∑ t ∈ grid X k, ∑ y ∈ X, ∑ z ∈ X, f t w y * f t w z) ≤ _
  simp_rw [e]
  rw [sum_comm]
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => sum_comm)) h

lemma marked_lower (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hl : ∀ j ∈ X, degree F j ≤ 0.24*S X.card k)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (k-2)) :
    4*(X.card:ℝ)^2*s < massSum X k F (k*s) := by
  obtain ⟨_,h,h'⟩ := tail_space hk ht hn
  let f := surplus X.card k F
  have hp : ∀ i ∈ X, 0 ≤ f i := fun _ hx => surplus_nonneg (by omega : 5 ≤ k) (by omega)
    (erasure_upper (by omega) hi) hu hf hc hx
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have g := (column_scale hk ht hn hs he).2.1
  have h₁ : (∑ w ∈ X, ∑ y ∈ X, (0.75*((col X k F w y).card : ℝ) -
      (0.30*(k*s)+4*(k*s)*f w+4*(k*s)*f y))) ≤ massSum X k F (k*s) := by
    unfold massSum
    rw [sum_comm (s := grid X k)]
    refine sum_le_sum fun w hw => ?_
    rw [sum_comm (s := grid X k)]
    refine sum_le_sum fun y hy => ?_
    rw [total_mark,add_assoc]
    apply tangent_lower (filter_subset ..) (by have := hp w hw; have := hp y hy; positivity)
      (by positivity) _ (fun _ ha _ hb ne => col_codegree (by omega) ha hb ne) (by positivity) g
    intro i hi'
    have h₂ := column_cap hk ht hn hu hf hc hi hl hs he hw hy hi'
    unfold f
    unfold col at h₂
    linarith only [h₂]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h₁
  have h₂ := entries (by omega) (by omega) hu hc he
  have h₃ : (∑ i ∈ X, f i) ≤ 1 := surplus_sum (by omega : 5 ≤ k) (by omega) hu hc
  have hx : 2800 ≤ (X.card:ℝ) := by exact_mod_cast (show 2800 ≤ X.card by omega)
  have hv : (0:ℝ) < X.card := by linarith
  linarith only [h₁,h₂,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (X.card:ℝ)*k*s by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ (X.card:ℝ)*k*s by positivity),
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ (X.card:ℝ)^2*s by positivity),
    show 0 < (X.card:ℝ)^2*s by positivity]

end Furedi.Small
