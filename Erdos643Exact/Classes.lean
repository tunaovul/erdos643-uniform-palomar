module

public import Erdos643Exact.Differences
public import Mathlib.Data.Finset.Max

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A finite variance argument for the two degree classes, PROOF.md §5.1. -/

@[expose] public section

open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X H L : Finset V} {b : V → ℝ} {t : ℝ}

omit [DecidableEq V] in
lemma short_interval (hz : ∑ i ∈ X, b i = 0) (a : ℝ)
    (h : ∀ i ∈ X, a - t ≤ b i ∧ b i ≤ a) :
    4 * (∑ i ∈ X, b i ^ 2) ≤ X.card * t^2 := by
  have hs : ∑ i ∈ X, (4 * b i ^ 2 - 4 * (2*a-t) * b i) ≤ ∑ _i ∈ X, t^2 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := h i hi
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu), sq_nonneg (2*a-t)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hz, mul_zero, sub_zero, sum_const, nsmul_eq_mul] at hs
  exact hs

omit [DecidableEq V] in
lemma sum_sq_diff (hz : ∑ i ∈ X, b i = 0) :
    (∑ i ∈ X, ∑ j ∈ X, (b i - b j)^2) = 2 * X.card * (∑ i ∈ X, b i^2) := by
  have aux : ∀ i, (∑ j ∈ X, (b i - b j)^2) =
      X.card * b i ^ 2 + ∑ j ∈ X, b j ^ 2 := by
    intro i
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero,
      sum_const, nsmul_eq_mul]
  simp_rw [aux, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

omit [DecidableEq V] in
private lemma cross_sum (hs : L ⊆ X) (ht : t ≤ 1)
    (h : ∀ i ∈ H, ∀ j ∈ L, 1-t ≤ b i - b j ∨ 1-t ≤ b j - b i) :
    (H.card : ℝ) * L.card * (1-t)^2 ≤ ∑ i ∈ H, ∑ j ∈ X, (b i - b j)^2 := by
  calc
    _ = ∑ _i ∈ H, ∑ _j ∈ L, (1-t)^2 := by simp [mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => le_trans (b := ∑ j ∈ L, (b i - b j)^2) ?_ ?_
      · apply sum_le_sum
        intro j hj
        rcases h i hi j hj with h'|h'
        · exact pow_le_pow_left₀ (by linarith) h' _
        · rw [← neg_sq (b i - b j), neg_sub]
          exact pow_le_pow_left₀ (by linarith) h' _
      · exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _

lemma separated_classes (hz : ∑ i ∈ X, b i = 0)
    (ht : t ≤ 1) (hd : Disjoint H L) (he : H ∪ L = X)
    (h : ∀ i ∈ H, ∀ j ∈ L, 1-t ≤ b i - b j)
    (hv : (X.card : ℝ) * (∑ i ∈ X, b i^2) < 2 * (X.card - (2:ℝ)) * (1-t)^2) :
    H.card ≤ 1 ∨ L.card ≤ 1 := by
  by_contra! hc
  have hs : H ⊆ X := he ▸ subset_union_left
  have ls : L ⊆ X := he ▸ subset_union_right
  have p := cross_sum (H := H) (b := b) ls ht fun i hi j hj => Or.inl (h i hi j hj)
  have q := cross_sum (H := L) (b := b) hs ht fun j hj i hi => Or.inr (h i hi j hj)
  have pq := add_le_add p q
  rw [← sum_union hd, he, sum_sq_diff hz] at pq
  have e : (X.card : ℝ) = H.card + (L.card : ℝ) := by
    exact_mod_cast (he ▸ card_union_of_disjoint hd : X.card = H.card + L.card)
  have h₁ : (2 : ℝ) ≤ H.card := by exact_mod_cast (show 2 ≤ H.card from hc.1)
  have h₂ : (2 : ℝ) ≤ L.card := by exact_mod_cast (show 2 ≤ L.card from hc.2)
  have h₃ : 2 * ((X.card : ℝ) - 2) ≤ (H.card : ℝ) * L.card := by
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  linarith only [pq, hv, mul_le_mul_of_nonneg_right h₃ (sq_nonneg (1-t))]

/-- The first three inequalities of (5.1) force a single exceptional value. -/
lemma isolated_value (hx : X.Nonempty) (hz : ∑ i ∈ X, b i = 0)
    (ht : 0 ≤ t) (ht' : t < 1/3)
    (hd : ∀ i ∈ X, ∀ j ∈ X, b i - b j ≤ t ∨ 1-t ≤ b i - b j)
    (hv₁ : X.card * t^2 < 4 * (∑ i ∈ X, b i^2))
    (hv₂ : (X.card : ℝ) * (∑ i ∈ X, b i^2) < 2 * (X.card - (2:ℝ)) * (1-t)^2) :
    (∃ x ∈ X, ∀ i ∈ X.erase x, 1-t ≤ b x - b i) ∨
    (∃ y ∈ X, ∀ i ∈ X.erase y, 1-t ≤ b i - b y) := by
  obtain ⟨x,hx,hmax⟩ := X.exists_max_image b hx
  let H := X.filter fun i => b x - b i ≤ t
  let L := X.filter fun i => ¬ b x - b i ≤ t
  have he : H ∪ L = X := filter_union_filter_not_eq _ _
  have hdis : Disjoint H L := disjoint_filter_filter_not _ _ _
  have xh : x ∈ H := mem_filter.mpr ⟨hx,by simpa⟩
  have sep : ∀ i ∈ H, ∀ j ∈ L, 1-t ≤ b i - b j := by
    intro i hi j hj
    obtain ⟨hi, hxi⟩ := mem_filter.mp hi
    obtain ⟨hj, hxj⟩ := mem_filter.mp hj
    have h' := (hd x hx j hj).resolve_left hxj
    exact (hd i hi j hj).resolve_left (by linarith)
  have hl : L.Nonempty := by
    by_contra h
    apply hv₁.not_ge
    apply short_interval hz (b x)
    intro i hi
    refine ⟨?_, hmax i hi⟩
    have he : b x - b i ≤ t := by
      by_contra hn
      exact h ⟨i, mem_filter.mpr ⟨hi,hn⟩⟩
    linarith
  rcases separated_classes hz (by linarith : t ≤ 1) hdis he sep hv₂ with h|h
  · left
    refine ⟨x,hx,fun i hi => sep x xh i ?_⟩
    obtain ⟨ne, hi⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨hi, fun hu => ne (card_le_one.mp h i (mem_filter.mpr ⟨hi,hu⟩) x xh)⟩
  · right
    obtain ⟨y,hy⟩ := hl
    refine ⟨y,(mem_filter.mp hy).1,fun i hi => sep i ?_ y hy⟩
    obtain ⟨ne, hi⟩ := mem_erase.mp hi
    exact (mem_union.mp (show i ∈ H ∪ L by rwa [he])).resolve_right
      fun hil => ne (card_le_one.mp h i hil y hy)

end Furedi.Spectral
