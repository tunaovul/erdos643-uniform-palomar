module

public import Erdos643Exact.Kernel

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The projection bound for the distance from any star, PROOF.md (5.3). -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral
variable {V : Type*} [DecidableEq V] {X A : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V}

lemma sdiff_star (hu : F ⊆ X.powersetCard k) (x : V) :
    F \ star X k x = outside F x := by
  ext A
  by_cases h : A ∈ F
  · obtain ⟨s,c⟩ := mem_powersetCard.mp (hu h)
    simp [h,s,c]
  · simp [h]

lemma delta_sum (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k) (hx : x ∈ X) :
    delta X k F = (∑ A ∈ outside F x, residual X k F A) -
      ∑ A ∈ missing X k F x, residual X k F A := by
  let r := residual X k F
  have hv := residual_vanish hk hn hu
  have hm : ∑ A ∈ star X k x, r A = 0 := by
    simpa only [moment, through_singleton] using hv {x} (by simpa) (by simp)
  have h₀ : ∑ A ∈ X.powersetCard k, r A = 0 := by
    simpa [moment, through] using hv ∅ (empty_subset _) (by simp)
  have he : r = fun A => (ind F A - avg X k F) - pointSum (coeff X k F) A := rfl
  rw [← sdiff_star hu, missing, sum_sdiff_sub_sum_sdiff, hm, sub_zero]
  change dot (X.powersetCard k) r r = _
  conv_lhs => arg 2; rw [he]
  rw [dot_sub_left, dot_sub_left, Vanish_ortho hv, sub_zero]
  have e : dot (X.powersetCard k) (fun _ => avg X k F) r = 0 := by
    rw [dot, ← mul_sum, h₀, mul_zero]
  rw [e, sub_zero, dot]
  simp_rw [ind, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu]

def changes (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) : ℝ :=
  (outside F x).card + ((missing X k F x).card : ℝ)

lemma residual_error (hk : 2 ≤ k) (hn : 2*k ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hx : x ∈ X) (ha : A ∈ X.powersetCard k) :
    |ind F A - ind (star X k x) A - residual X k F A| ≤
      changes X k F x * (X.card / N X.card k) := by
  have hc := (mem_powersetCard.mp ha).2
  have he : ind F A - ind (star X k x) A - residual X k F A =
      (∑ T ∈ F, kernel X.card k A T) - ∑ T ∈ star X k x, kernel X.card k A T := by
    rw [sum_kernel hc, kernel_star hk (by omega) hx ha, residual, centered]
    ring
  have aux : ∀ H : Finset (Finset V), |∑ T ∈ H, kernel X.card k A T| ≤
      H.card * (X.card / N X.card k) := by
    intro H
    apply (abs_sum_le_sum_abs ..).trans
    simpa using (sum_le_sum (s := H) fun T _ => kernel_bound (by omega) hn hc T)
  rw [he, ← sum_sdiff_sub_sum_sdiff, sdiff_star hu, changes, add_mul]
  exact (abs_sub _ _).trans (add_le_add (aux _) (aux _))

lemma distance_bound (hk : 2 ≤ k) (hn : 2*k ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hx : x ∈ X) :
    changes X k F x - (changes X k F x)^2 * (X.card / N X.card k) ≤ delta X k F := by
  let c := changes X k F x * (X.card / N X.card k)
  have h₁ : ∑ _A ∈ outside F x, (1-c) ≤ ∑ A ∈ outside F x, residual X k F A := by
    refine sum_le_sum fun A ha => ?_
    rw [← sdiff_star hu] at ha
    obtain ⟨fa,na⟩ := mem_sdiff.mp ha
    have h := (abs_le.mp (residual_error hk hn hu hx (hu fa))).2
    rw [ind, ind, ite_eq_left fa, ite_eq_right na] at h
    unfold c
    linarith
  have h₂ : ∑ A ∈ missing X k F x, residual X k F A ≤ ∑ _A ∈ missing X k F x, (c-1) := by
    refine sum_le_sum fun A ha => ?_
    obtain ⟨sa,na⟩ := mem_missing.mp ha
    have h := (abs_le.mp (residual_error hk hn hu hx (show A ∈ X.powersetCard k from
      (mem_filter.mp sa).1))).1
    rw [ind, ind, ite_eq_right na, ite_eq_left sa] at h
    unfold c
    linarith
  rw [delta_sum hk (by omega) hu hx]
  apply le_trans _ (sub_le_sub h₁ h₂)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold c changes
  exact le_of_eq (by ring)

/-- Equation (5.3). -/
theorem improve_outside (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ 3*k)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hx : x ∈ X) :
    let q := ((outside F x).card : ℝ)
    (2*q-2) - (2*q-2)^2 * (X.card / N X.card k) ≤ E X.card k := by
  have he := outside_eq (by omega) hx hu hc
  rw [floor_two hn hn'] at he
  have h : changes X k F x = 2 * ((outside F x).card : ℝ) - 2 := by
    rw [changes, he, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hd := distance_bound (by omega) (by omega) hu hx
  rw [h] at hd
  exact hd.trans (delta_le_E hk hn hu hf hc)

end Furedi.Spectral
