module

public import Erdos643Exact.ColumnProducts

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combining the two moments on the grid of ordered row pairs. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {w y z : V} {s : ℝ}

def mass (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) :=
  ∑ t ∈ grid X k, ∑ w ∈ X, ∑ y ∈ X, score X k F s t w y

lemma column_upper (hk : 4 ≤ k) (hf : Admissible F) (hs : 0 < s)
    (hle : (X.card:ℝ) * (((k:ℝ)^2 * (X.card-2).choose (k-4))/(2*s))^2 ≤ k/2) :
    (mass X k F s)^2 ≤ (X.card.choose (k-2) : ℝ)^2 *
      (4 * (X.card:ℝ)^2 * (1+5/2*k)) := by
  have h : (∑ y ∈ X, ∑ z ∈ X, ∑ w ∈ X, contrib X k F s w y z) ≤
      (X.card:ℝ)^2 * (1+5/2*k) := by
    rw [sq,mul_assoc]
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    rw [← add_sum_erase _ _ hy,mul_add,mul_one]
    apply add_le_add
    · simpa using (sum_le_card_nsmul X _ 1 fun w _ => contrib_bound hs X k F w y y)
    · have h₁ := sum_le_card_nsmul (X.erase y) _ _ fun z hz =>
        contrib_links hk hf hs hle y z (Ne.symm (mem_erase.mp hz).1)
      rw [nsmul_eq_mul] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (erase_subset ..))) (by positivity))
  let f := score X k F s
  unfold mass
  apply le_trans (sq_sum_le_card_mul_sum_sq ..)
  rw [show (grid X k).card = (X.card.choose (k-2))^2 by
    simp [grid, sq],Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans (sum_le_sum (s := grid X k) fun t _ => score_sq hk hf hs X t)
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  rw [sum_comm]
  have e : ∀ w, (∑ t ∈ grid X k, ∑ y ∈ X, ∑ z ∈ X, f t w y * f t w z) =
      ∑ y ∈ X, ∑ z ∈ X, contrib X k F s w y z := by
    intro w
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm
  change (∑ w ∈ X, ∑ t ∈ grid X k, ∑ y ∈ X, ∑ z ∈ X, f t w y * f t w z) ≤ _
  simp_rw [e]
  rw [sum_comm]
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => sum_comm)) h

lemma col_codegree (hk : 4 ≤ k) {i j : V} (hi : i ∈ X) (hj : j ∈ X) (hne : j ≠ i) :
    degree ((col X k F w y).filter (i ∈ ·)) j ≤ ((X.card-2).choose (k-4) : ℝ) := by
  have e : ((col X k F w y).filter (i ∈ ·)).filter (j ∈ ·) ⊆
      through (X.powersetCard (k-2)) {j,i} := by
    intro A ha
    simp only [mem_filter] at ha
    exact mem_through.mpr ⟨(mem_filter.mp ha.1.1).1,insert_subset ha.2
      (singleton_subset_iff.mpr ha.1.2)⟩
  have h := card_le_card e
  have c : ({j,i} : Finset V).card = 2 := by simp [hne]
  rw [through,card_filter_powersetCard_subset _ _ _ (insert_subset hj
    (singleton_subset_iff.mpr hi)) (by omega),c,show k-2-2=k-4 by omega] at h
  exact Nat.cast_le.mpr h

lemma column_lower (hk : 4 ≤ k) (hs : 0 < s)
    (hl : 100 * ((X.card-2).choose (k-4) : ℝ) * ((k-2 : ℕ) : ℝ)^2 ≤ (k:ℝ)*s/4)
    (hp : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X k F w y) i ≤ (k:ℝ)*s/4) :
    99/100 * (∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card : ℝ)) -
      (X.card:ℝ)^2 * ((k:ℝ)*s/4+2*s) ≤ mass X k F s := by
  unfold mass
  rw [sum_comm (s := grid X k),sq,mul_assoc,mul_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine sum_le_sum fun w hw => ?_
  rw [sum_comm (s := grid X k),mul_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [total_score]
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  exact first_lower (filter_subset ..) (hp w hw y hy)
    (fun _ hi _ hj ne => col_codegree hk hi hj ne) (by positivity) (by positivity) hs hl

end Furedi.Columns
