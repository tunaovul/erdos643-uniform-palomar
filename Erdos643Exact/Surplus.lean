module

public import Erdos643Exact.Chord

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Excess over the degree supplied by induction. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

def surplus (n k : ℕ) (F : Finset (Finset V)) (x : V) :=
  (degree F x - (S n k - B n k)) / S n k

lemma surplus_nonneg (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X) :
    0 ≤ surplus X.card k F x :=
  div_nonneg (sub_nonneg.mpr (degree_lower hi hu hf hc hx)) (S_pos (by omega)).le

lemma surplus_le (hk : 5 ≤ k) (hn : 2*k+1 ≤ n) :
    surplus n k F x ≤ degree F x / S n k := by
  apply div_le_div_of_nonneg_right _ (S_pos (by omega)).le
  rw [S_sub_B (by omega) (by omega)]
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma surplus_sum (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hc : F.card = bound X.card k) :
    ∑ x ∈ X, surplus X.card k F x ≤ 1 := by
  have e := total_excess (show 1 ≤ k by omega) (show k+1 ≤ X.card by omega)
  have h := blocks_mul (k := k) (show 1 ≤ X.card by omega)
  have g : X.card-1 ≤ (X.card-2).choose (k-2) := by
    apply le_trans _ (choose_lower (by omega) (by omega))
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left (X.card-2) (show 4 ≤ X.card-2-1 by omega)
    omega
  have g' : (X.card:ℝ)-1 ≤ S X.card k - B X.card k := by
    rw [S_sub_B (by omega) (by omega),← Nat.cast_one (R := ℝ),
      ← Nat.cast_sub (show 1 ≤ X.card by omega)]
    exact_mod_cast g
  unfold surplus
  rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,degree_sum hu,hc,← M,
    div_le_iff₀ (S_pos (by omega))]
  linarith only [e,h,g']

lemma surplus_trace (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < n)
    (he : T.card = k-1) :
    pointSum (degree F) T ≤ (pointSum (surplus n k F) T + 0.04) * S n k := by
  obtain ⟨hv,hk',_⟩ := tail_space hk ht hn
  have hp := S_pos (show k ≤ n by omega)
  have hg : ((k-1:ℕ):ℝ) * (S n k - B n k) ≤ 0.04 * S n k := by
    have h := Local.incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ n-1 by omega)
    rw [show n-1-1=n-2 by omega,show k-1-1=k-2 by omega] at h
    rw [S_sub_B (by omega) (by omega)]
    have a : 25*((k-1:ℕ):ℝ)^2 ≤ ((n-1:ℕ):ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)).trans
        (show 25*k^2 ≤ n-1 by omega)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n-1:ℕ):ℝ) by exact_mod_cast
      (show 0 < n-1 by omega))
    unfold S at *
    linarith only [mul_le_mul_of_nonneg_right a hp.le,
      congrArg (fun t : ℝ => ((k-1:ℕ):ℝ)*t) h]
  unfold pointSum surplus
  rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,he,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hg]

lemma surplus_average_at {b : ℕ} (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hb : 0 < b) (hv : b*k ≤ X.card-U.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hs : U ⊆ X) (hd : U.card ≤ k-1) :
    ∑ T ∈ traces X k U, pointSum (surplus X.card k F) (T \ U) ≤
      (traces X k U).card / (b:ℝ) := by
  let f := surplus X.card k F
  have e : ∀ T ∈ traces X k U, pointSum f (T \ U) =
      ∑ x ∈ X, if x ∈ T \ U then f x else 0 := by
    intro T ht
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (sdiff_subset.trans (mem_powersetCard.mp (mem_through.mp ht).1).1)]
    rfl
  rw [sum_congr rfl e,sum_comm]
  apply le_trans (b := ∑ x ∈ X, ((traces X k U).card / (b:ℝ)) * f x)
  · refine sum_le_sum fun x hx => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (surplus_nonneg hk hn hi hu hf hc hx)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    have h := traces_at hs hd hx
    have g : ((traces X k U).filter (fun T => x ∈ T \ U)).card * b ≤
        (traces X k U).card := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ hv).trans h
    exact_mod_cast g
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (surplus_sum hk hn hu hc)

lemma surplus_average (hk : 10 ≤ k) (hn : 280*k ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hs : U ⊆ X) (hd : U.card ≤ k-1) :
    ∑ T ∈ traces X k U, pointSum (surplus X.card k F) (T \ U) ≤
      (traces X k U).card / (250:ℝ) := by
  simpa only [Nat.cast_ofNat] using surplus_average_at (b := 250) (by omega) (by omega)
    (by decide) (by omega) hi hu hf hc hs hd

end Furedi.Small
