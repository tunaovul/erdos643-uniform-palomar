module

public import Erdos643Exact.ColumnSquare

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Contributions to the second moment, summed over the row pairs. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {w y z : V} {s : ℝ}

def grid (X : Finset V) (k : ℕ) :=
  X.powersetCard (k-2) ×ˢ X.powersetCard (k-2)

lemma grid_sub (X : Finset V) (F : Finset (Finset V)) (k : ℕ) (w y : V) :
    pairs (col X k F w y) ⊆ grid X k :=
  (filter_subset ..).trans (product_subset_product (filter_subset ..) (filter_subset ..))

lemma total_score (X : Finset V) (F : Finset (Finset V)) (k : ℕ) (s : ℝ) (w y : V) :
    (∑ t ∈ grid X k, score X k F s t w y) =
      ((pairs (col X k F w y)).card : ℝ) / ((col X k F w y).card + 2*s) := by
  unfold score
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (grid_sub ..),sum_const,
    nsmul_eq_mul,div_eq_mul_inv]

def contrib (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) (w y z : V) :=
  ∑ t ∈ grid X k, score X k F s t w y * score X k F s t w z

lemma contrib_eq (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (s : ℝ) (w y z : V) :
    contrib X k F s w y z =
    ((pairs (col X k F w y ∩ col X k F w z)).card : ℝ) /
      (((col X k F w y).card + 2*s)*((col X k F w z).card + 2*s)) := by
  have e : (grid X k).filter (fun t =>
      t ∈ pairs (col X k F w y) ∧ t ∈ pairs (col X k F w z)) =
      pairs (col X k F w y ∩ col X k F w z) := by
    ext t
    rw [mem_filter,and_iff_right_of_imp (fun h => grid_sub _ _ _ _ _ h.1)]
    simp only [pairs,mem_filter,mem_product,mem_inter]
    tauto
  unfold contrib score
  simp_rw [ite_mul,zero_mul,mul_ite_zero,← ite_and]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_inv]

lemma contrib_bound (hs : 0 < s) (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (w y z : V) :
    contrib X k F s w y z ≤ 1 := by
  rw [contrib_eq,div_le_iff₀ (by positivity),one_mul]
  have h := card_le_card (show pairs (col X k F w y ∩ col X k F w z) ⊆
    col X k F w y ×ˢ col X k F w z from
    (filter_subset ..).trans (product_subset_product inter_subset_left inter_subset_right))
  rw [card_product] at h
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_mul]
  gcongr <;> linarith

lemma contrib_links (hk : 4 ≤ k) (hf : Admissible F) (hs : 0 < s)
    (hle : (X.card:ℝ) * (((k:ℝ)^2 * (X.card-2).choose (k-4))/(2*s))^2 ≤ k/2)
    (y z : V) (he : y ≠ z) :
    (∑ w ∈ X, contrib X k F s w y z) ≤ 5/2 * (k:ℝ) := by
  obtain ⟨E,hc,h⟩ := col_links hk hf X he
  let a := ((k:ℝ)^2 * (X.card-2).choose (k-4))/(2*s)
  have hh : (∑ w ∈ X, contrib X k F s w y z) ≤
      ∑ w ∈ X, ((if w ∈ E then (1:ℝ) else 0) + a^2) := by
    refine sum_le_sum fun w hw => ?_
    by_cases hw' : w ∈ E
    · rw [ite_eq_left hw']
      exact le_add_of_le_of_nonneg (contrib_bound hs ..) (sq_nonneg _)
    rw [ite_eq_right hw',zero_add,contrib_eq]
    rcases h w hw hw' with e|e
    · have c := card_le_card (show pairs (col X k F w y ∩ col X k F w z) ⊆
        (col X k F w y ∩ col X k F w z) ×ˢ (col X k F w y ∩ col X k F w z)
        from filter_subset ..)
      rw [card_product,← sq] at c
      unfold a
      rw [div_pow,sq (2*s)]
      apply div_le_div₀ (by positivity) (by exact_mod_cast (c.trans (Nat.pow_le_pow_left e 2))) (by positivity)
      gcongr <;> simp
    · rw [e,card_empty,Nat.cast_zero,zero_div]; exact sq_nonneg _
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at hh
  have h' : ((X ∩ E).card : ℝ) ≤ 2 * (k:ℝ) := by
    exact_mod_cast (card_le_card inter_subset_right : (X ∩ E).card ≤ E.card).trans hc
  change (X.card:ℝ) * a^2 ≤ _ at hle
  linarith only [hh,h',hle]

end Furedi.Columns
