module

public import Erdos643Exact.Parameters

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Constants and sums of point weights on the uniform slice. -/

@[expose] public section

open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X A : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x y : V} {b : V → ℝ} {f : Finset V → ℝ}

def pointSum (b : V → ℝ) (A : Finset V) := ∑ i ∈ A, b i

lemma dot_pointSum (hu : F ⊆ X.powersetCard k) (b : V → ℝ) (f : Finset V → ℝ) :
    dot F (pointSum b) f = ∑ i ∈ X, b i * moment F f {i} := by
  unfold dot pointSum moment through
  simp_rw [sum_filter, mul_sum, sum_mul, singleton_subset_iff, mul_ite_zero]
  rw [sum_comm (s := X)]
  refine sum_congr rfl fun A ha => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp (hu ha)).1]

lemma sum_pointSum (hu : F ⊆ X.powersetCard k) (b : V → ℝ) :
    ∑ A ∈ F, pointSum b A = ∑ i ∈ X, b i * (F.filter (i ∈ ·)).card := by
  simpa [dot, moment, through] using dot_pointSum hu b (fun _ => 1)

lemma sum_pointSum_slice (hk : 0 < k) (X : Finset V) (b : V → ℝ) :
    ∑ A ∈ X.powersetCard k, pointSum b A = (∑ i ∈ X, b i) * S X.card k := by
  rw [sum_pointSum (X := X) (k := k) (Subset.refl _), sum_mul]
  exact sum_congr rfl fun i hi => by
    change b i * ((star X k i).card : ℝ) = _
    rw [card_star hi hk]; rfl

lemma through_singleton (X : Finset V) (k : ℕ) (x : V) :
    through (X.powersetCard k) {x} = star X k x := by
  ext A
  simp [and_assoc]

lemma star_filter_card (hk : 2 ≤ k) (hn : k ≤ X.card) (hx : x ∈ X) (hy : y ∈ X) :
    (((star X k x).filter (y ∈ ·)).card : ℝ) =
      (S X.card k - B X.card k) + if y = x then B X.card k else 0 := by
  by_cases e : y = x
  · subst y
    have h : (star X k x).filter (x ∈ ·) = star X k x :=
      filter_true_of_mem fun _ ha => (mem_star.mp ha).2.2
    rw [h, card_star hx (by omega), ite_eq_left rfl, sub_add_cancel]
    rfl
  · have eq : (star X k x).filter (y ∈ ·) = through (X.powersetCard k) {y,x} := by
      ext A
      simp only [mem_filter, mem_star, mem_through, mem_powersetCard, insert_subset_iff,
        singleton_subset_iff]
      tauto
    have hcard : ({y,x} : Finset V).card = 2 := by simp [e]
    rw [eq, through, card_filter_powersetCard_subset {y,x} X k (insert_subset hy (singleton_subset_iff.mpr hx)) (by omega),
      hcard, ite_eq_right e, add_zero, S_sub_B hk hn]

lemma moment_pointSum (hk : 2 ≤ k) (hn : k ≤ X.card) (hx : x ∈ X)
    (hb : ∑ i ∈ X, b i = 0) :
    moment (X.powersetCard k) (pointSum b) {x} = B X.card k * b x := by
  rw [moment, through_singleton, sum_pointSum (X := X) (k := k)
    (show star X k x ⊆ X.powersetCard k from filter_subset _ _)]
  calc
    _ = ∑ i ∈ X, (b i * (S X.card k - B X.card k) +
          if i = x then b i * B X.card k else 0) :=
      sum_congr rfl fun i hi => by rw [star_filter_card hk hn hx hi, mul_add, mul_ite_zero]
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hb]; simp [hx, mul_comm]

lemma dot_pointSum_self (hk : 2 ≤ k) (hn : k ≤ X.card) (hb : ∑ i ∈ X, b i = 0) :
    dot (X.powersetCard k) (pointSum b) (pointSum b) =
      B X.card k * ∑ i ∈ X, (b i)^2 := by
  rw [dot_pointSum (X := X) (k := k) (Subset.refl _), mul_sum]
  exact sum_congr rfl fun i hi => by rw [moment_pointSum hk hn hi hb]; ring

lemma disjoint_slice (X A : Finset V) (k : ℕ) :
    (X.powersetCard k).filter (Disjoint A) = (X \ A).powersetCard k := by
  ext T
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, hd⟩
    exact ⟨fun i hi => mem_sdiff.mpr ⟨hs hi, disjoint_left.mp hd.symm hi⟩, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨⟨hs.trans sdiff_subset, hc⟩, disjoint_left.mpr fun i hi h =>
      (mem_sdiff.mp (hs h)).2 hi⟩

lemma adj_const (ha : A ∈ X.powersetCard k) (a : ℝ) :
    adj (X.powersetCard k) (fun _ => a) A = ((X.card-k).choose k : ℝ) * a := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
  rw [adj, disjoint_slice, sum_const, card_powersetCard, card_sdiff_of_subset hs, hc, nsmul_eq_mul]

lemma adj_pointSum (hk : 0 < k) (ha : A ∈ X.powersetCard k) (hb : ∑ i ∈ X, b i = 0) :
    adj (X.powersetCard k) (pointSum b) A = -D X.card k * pointSum b A := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
  rw [adj, disjoint_slice, sum_pointSum_slice hk, card_sdiff_of_subset hs, hc, sum_sdiff_eq_sub hs,
    hb, S, D, pointSum, show X.card-k-1 = X.card-1-k by omega]
  ring

lemma Vanish_ortho (hv : Vanish X k 2 f) (b : V → ℝ) :
    dot (X.powersetCard k) (pointSum b) f = 0 := by
  rw [dot_pointSum (X := X) (k := k) (Subset.refl _)]
  exact sum_eq_zero fun i hi => by rw [hv {i} (by simpa) (by simp), mul_zero]

end Furedi.Spectral
