module

public import Erdos643Exact.PointSum

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The explicit projection in Lemma 7. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X A : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V}

def ind (F : Finset (Finset V)) (A : Finset V) : ℝ := if A ∈ F then 1 else 0

def degree (F : Finset (Finset V)) (x : V) : ℝ := (F.filter (x ∈ ·)).card

def avg (X : Finset V) (k : ℕ) (F : Finset (Finset V)) : ℝ := F.card / N X.card k

def offset (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) : ℝ :=
  degree F x - (k : ℝ) * F.card / X.card

def coeff (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) : ℝ :=
  offset X k F x / B X.card k

def centered (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (A : Finset V) :=
  ind F A - avg X k F

def residual (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (A : Finset V) :=
  centered X k F A - pointSum (coeff X k F) A

def delta (X : Finset V) (k : ℕ) (F : Finset (Finset V)) :=
  dot (X.powersetCard k) (residual X k F) (residual X k F)

lemma delta_nonneg (X : Finset V) (k : ℕ) (F : Finset (Finset V)) :
    0 ≤ delta X k F := dot_nonneg _ _

lemma sum_ind {T : Finset (Finset V)} (hu : F ⊆ T) :
    ∑ A ∈ T, ind F A = (F.card : ℝ) := by
  simp [ind, inter_eq_right.mpr hu]

lemma dot_ind (hu : F ⊆ X.powersetCard k) :
    dot (X.powersetCard k) (ind F) (ind F) = F.card := by
  rw [← sum_ind hu]
  exact sum_congr rfl fun A _ => by simp [ind]

lemma degree_sum (hu : F ⊆ X.powersetCard k) :
    ∑ i ∈ X, degree F i = (k : ℝ) * F.card := by
  have h := sum_pointSum hu (fun _ => 1)
  simp only [one_mul] at h
  unfold degree
  rw [← h]
  calc
    _ = ∑ _A ∈ F, (k : ℝ) := sum_congr rfl fun A ha => by
      simp [pointSum, (mem_powersetCard.mp (hu ha)).2]
    _ = _ := by simp [mul_comm]

lemma coeff_sum (hn : 0 < X.card) (hu : F ⊆ X.powersetCard k) :
    ∑ i ∈ X, coeff X k F i = 0 := by
  have hn' : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold coeff offset
  rw [← sum_div, sum_sub_distrib, degree_sum hu, sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hn', sub_self, zero_div]

lemma centered_sum (hn : k ≤ X.card) (hu : F ⊆ X.powersetCard k) :
    ∑ A ∈ X.powersetCard k, centered X k F A = 0 := by
  unfold centered avg
  rw [sum_sub_distrib, sum_ind hu, sum_const, nsmul_eq_mul, card_powersetCard]
  change (F.card : ℝ) - N X.card k * _ = 0
  rw [mul_div_cancel₀ _ (N_pos hn).ne', sub_self]

lemma moment_centered (hk : 1 ≤ k) (hn : k ≤ X.card) (hu : F ⊆ X.powersetCard k) (hx : x ∈ X) :
    moment (X.powersetCard k) (centered X k F) {x} = offset X k F x := by
  have hfilter : (star X k x).filter (· ∈ F) = F.filter (x ∈ ·) := by
    ext A
    by_cases ha : A ∈ F
    · obtain ⟨s,c⟩ := mem_powersetCard.mp (hu ha)
      simp [ha,s,c]
    · simp [ha]
  unfold moment centered ind avg offset degree
  rw [through_singleton, sum_sub_distrib, ← sum_filter, hfilter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, card_star hx hk]
  congr 1
  change S X.card k * _ = _
  have h₁ := (N_pos hn).ne'
  have h₂ : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linarith [congrArg (fun t : ℝ => t * F.card) (S_mul hk hn)]

lemma residual_vanish (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k) :
    Vanish X k 2 (residual X k F) := by
  have hb := coeff_sum (by omega) hu
  intro I hi hc
  have hm : moment (X.powersetCard k) (residual X k F) I =
      moment (X.powersetCard k) (centered X k F) I -
      moment (X.powersetCard k) (pointSum (coeff X k F)) I := sum_sub_distrib _ _
  rw [hm]
  by_cases h : I.card = 0
  · have e : through (X.powersetCard k) ∅ = X.powersetCard k := by ext; simp
    rw [card_eq_zero.mp h, moment, moment, e, centered_sum (by omega) hu,
      sum_pointSum_slice (by omega), hb, zero_mul, sub_zero]
  · obtain ⟨x,rfl⟩ := card_eq_one.mp (show I.card = 1 by omega)
    have hx := singleton_subset_iff.mp hi
    rw [moment_centered (by omega) (by omega) hu hx, moment_pointSum hk (by omega) hx hb,
      coeff, mul_div_cancel₀ _ (B_pos hn).ne', sub_self]

lemma disjoint_energy (hu : F ⊆ X.powersetCard k) :
    dot (X.powersetCard k) (adj (X.powersetCard k) (ind F)) (ind F) =
    ((∑ A ∈ F, (F.filter (Disjoint A)).card : ℕ) : ℝ) := by
  unfold dot ind
  simp_rw [mul_ite_zero, mul_one]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu, Nat.cast_sum]
  refine sum_congr rfl fun A _ => ?_
  have he : ((X.powersetCard k).filter (Disjoint A)).filter (· ∈ F) = F.filter (Disjoint A) := by
    ext T
    by_cases h : T ∈ F
    · simp only [mem_filter, hu h, h, true_and, and_true]
    · simp [h]
  unfold adj
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]

end Furedi.Spectral
