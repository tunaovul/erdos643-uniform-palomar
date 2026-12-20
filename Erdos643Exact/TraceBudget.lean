module

public import Erdos643Exact.PriceLine

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Count just the points of a trace outside a prescribed subset. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {D : Finset V}

lemma traces_at_exact (hs : D ⊆ X) (hd : D.card ≤ k-1) (hx : x ∈ X) :
    ((traces X k D).filter (fun T => x ∈ T \ D)).card * (X.card-D.card) ≤
      (traces X k D).card * (k-1-D.card) := by
  by_cases e : x ∈ D
  · simp [e]
  by_cases h : D.card = k-1
  · have eq : ((traces X k D).filter fun T => x ∈ T \ D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨ht,xt⟩ := mem_filter.mp ht
      obtain ⟨ht,dt⟩ := mem_through.mp ht
      have eq := eq_of_subset_of_card_le dt ((mem_powersetCard.mp ht).2.trans h.symm).le
      exact e (eq.symm ▸ (mem_sdiff.mp xt).1)
    rw [eq]; simp
  have eq : ((traces X k D).filter fun T => x ∈ T \ D) = traces X k (insert x D) := by
    ext
    simp only [traces,mem_filter,mem_sdiff,mem_through,insert_subset_iff,e,not_false_eq_true]
    tauto
  have h₁ := card_le_card hs
  have h₂ := card_le_card (insert_subset hx hs)
  rw [card_insert_of_notMem e] at h₂
  rw [eq,traces,traces,through,through,
    card_filter_powersetCard_subset _ _ _ (insert_subset hx hs)
      (by rw [card_insert_of_notMem e]; omega),
    card_filter_powersetCard_subset _ _ _ hs hd,card_insert_of_notMem e,mul_comm]
  have g := Nat.add_one_mul_choose_eq (X.card-(D.card+1)) (k-1-(D.card+1))
  rw [show X.card-(D.card+1)+1=X.card-D.card by omega,
    show k-1-(D.card+1)+1=k-1-D.card by omega] at g
  rw [g]


lemma sum_baseline {d : ℝ} (hk : 2 ≤ k) (hn : k ≤ n)
    (a : ((k-1:ℕ):ℝ)^2 ≤ d*((n-1:ℕ):ℝ)) (he : T.card = k-1) :
    pointSum (degree F) T ≤ (pointSum (surplus n k F) T + d) * S n k := by
  have hp := S_pos (show k ≤ n by omega)
  have hg : ((k-1:ℕ):ℝ) * (S n k - B n k) ≤ d * S n k := by
    have h := Local.incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ n-1 by omega)
    rw [show n-1-1=n-2 by omega,show k-1-1=k-2 by omega] at h
    rw [S_sub_B (by omega) (by omega)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n-1:ℕ):ℝ) by exact_mod_cast
      (show 0 < n-1 by omega))
    unfold S at *
    linarith only [mul_le_mul_of_nonneg_right a hp.le,
      congrArg (fun t : ℝ => ((k-1:ℕ):ℝ)*t) h]
  unfold pointSum surplus
  rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,he,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hg]


lemma trace_budget {f : V → ℝ} {d : ℝ} (hs : U ⊆ X) (hd : U.card ≤ k-1)
    (he : ∀ x ∈ X, 0 ≤ f x) (hn : U.card < X.card)
    (hb : ((k-1-U.card:ℕ):ℝ)*(∑ x ∈ X \ U, f x) ≤ d*((X.card-U.card:ℕ):ℝ)) :
    (∑ T ∈ traces X k U, pointSum f (T \ U)) ≤ d*(traces X k U).card := by
  have e : ∀ T ∈ traces X k U, pointSum f (T \ U) =
      ∑ x ∈ X \ U, if x ∈ T \ U then f x else 0 := by
    intro T ht
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (sdiff_subset_sdiff (mem_powersetCard.mp (mem_through.mp ht).1).1 (Subset.refl _))]
    rfl
  rw [sum_congr rfl e,sum_comm]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn) : (0:ℝ) < _)
  rw [sum_mul]
  apply le_trans (b := ∑ x ∈ X \ U, ((traces X k U).card:ℝ)*((k-1-U.card:ℕ):ℝ)*f x)
  · refine sum_le_sum fun x hx => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (he x (mem_sdiff.mp hx).1)
    exact_mod_cast traces_at_exact hs hd (mem_sdiff.mp hx).1
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (traces X k U).card)]

end Furedi.Small
