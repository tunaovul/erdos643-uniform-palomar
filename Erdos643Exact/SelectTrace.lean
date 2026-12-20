module

public import Erdos643Exact.TraceAverage

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finding a trace with many extensions and low extra degree. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B T D W : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V} {a : ℝ}

lemma total_small (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hc : F.card = bound X.card k) : (F.card:ℝ) ≤ 2*S X.card k := by
  have e := Nat.add_one_mul_choose_eq (X.card-2) (k-2)
  rw [show X.card-2+1=X.card-1 by omega,show k-2+1=k-1 by omega] at e
  have h : (X.card-1)/k ≤ (X.card-1).choose (k-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    exact (Nat.div_mul_le_self ..).trans ((Nat.le_mul_of_pos_right _
      (Nat.choose_pos (show k-2 ≤ X.card-2 by omega))).trans
        (e.le.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))))
  rw [hc,bound,Nat.cast_add,S,two_mul]
  exact add_le_add le_rfl (Nat.cast_le.mpr h)

lemma extra_sum (hu : F ⊆ X.powersetCard k) (hd : D ⊆ X) (hd' : D.card ≤ k-1) :
    (∑ T ∈ traces X k D, pointSum (degree F) (T \ D)) * ((X.card-D.card:ℕ):ℝ) ≤
      (traces X k D).card * (k:ℝ)^2 * F.card := by
  have e : ∀ T ∈ traces X k D, pointSum (degree F) (T \ D) =
      ∑ x ∈ X, if x ∈ T \ D then degree F x else 0 := by
    intro T ht
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (sdiff_subset.trans (mem_powersetCard.mp (mem_through.mp ht).1).1)]
    rfl
  rw [sum_congr rfl e,sum_comm,sum_mul,show (traces X k D).card * (k:ℝ)^2 * F.card =
    (traces X k D).card * (k:ℝ) * (k * (F.card:ℝ)) by ring,← degree_sum hu,mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast traces_at hd hd' hx) (degree_nonneg ..)

lemma trace_cost (hk : 32 ≤ k) (hn : farLimit k ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hc : F.card = bound X.card k)
    (hd : D ⊆ X) (hd' : D.card ≤ k-1) :
    1000*(k:ℝ)*(∑ T ∈ traces X k D, pointSum (degree F) (T \ D)) ≤
      (traces X k D).card * S X.card k := by
  have hv := Local.cube_space hk (Local.far_space hk hn).2
  have hv' : 2000*(k:ℝ)^3 ≤ ((X.card-D.card:ℕ):ℝ) := by
    have e : 4000*k^3 ≤ k^7 := by
      rw [show k^7=k^4*k^3 by ring]
      exact Nat.mul_le_mul_right _ ((by decide : 4000 ≤ 32^4).trans (Nat.pow_le_pow_left hk 4))
    have h := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by decide)
    rw [pow_one] at h
    unfold farLimit at hn
    exact_mod_cast (show 2000*k^3 ≤ X.card-D.card by omega)
  have hs := S_pos (show k ≤ X.card by omega)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((X.card-D.card:ℕ):ℝ) by
    exact Nat.cast_pos.mpr (by omega))
  linarith only [mul_le_mul_of_nonneg_left (extra_sum hu hd hd')
      (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left (total_small (by omega) (by omega) hc)
      (show 0 ≤ (traces X k D).card * (k:ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ (traces X k D).card * S X.card k by positivity)]

lemma through_trace (hu : F ⊆ X.powersetCard k)
    (ht : T ∈ X.powersetCard (k-1)) (hk : 1 ≤ k) :
    (through F T).card ≤ X.card := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  apply le_trans (card_le_card (filter_subset_filter (T ⊆ ·) hu))
  rw [card_filter_powersetCard_subset _ _ _ hs (by omega),hc,show k-(k-1)=1 by omega,
    Nat.choose_one_right]
  exact Nat.sub_le ..

lemma select_trace (hk : 32 ≤ k) (hn : farLimit k ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hc : F.card = bound X.card k)
    (hd : D ⊆ X) (hd' : D.card ≤ k-1) (ha : Dense X k F D a) (ha₁ : a ≤ 1) (ha₀ : 1/4 ≤ a) :
    ∃ T ∈ traces X k D, (a-1/20)*X.card ≤ ((through F T).card:ℝ) ∧
      20*k*pointSum (degree F) (T \ D) ≤ S X.card k := by
  have hv := Local.cube_space hk (Local.far_space hk hn).2
  have hs := S_pos (show k ≤ X.card by omega)
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have ht : (0:ℝ) < (traces X k D).card := by
    rw [traces,through,card_filter_powersetCard_subset _ _ _ hd hd']
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  by_contra! h
  have hh : (∑ T ∈ traces X k D, ((through F T).card:ℝ)) * S X.card k ≤
      ∑ T ∈ traces X k D, ((a-1/20)*X.card*S X.card k +
        (X.card:ℝ)*(20*k)*pointSum (degree F) (T \ D)) := by
    rw [sum_mul]
    refine sum_le_sum fun T hT => ?_
    rcases lt_or_ge ((through F T).card:ℝ) ((a-1/20)*X.card) with hl|hl
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hl.le hs.le) ?_
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => degree_nonneg ..)
    have g := through_trace hu (mem_through.mp hT).1 (show 1 ≤ k by omega)
    have j : 0 ≤ a-1/20 := by linarith
    linarith only [mul_le_mul_of_nonneg_left (h T hT hl).le hp.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr g) hs.le,
      show 0 ≤ (a-1/20)*X.card*S X.card k by positivity]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hx : a*(X.card:ℝ) - (X.card:ℝ)/100 ≤ a*((X.card-(k-1):ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : k-1 ≤ X.card)]
    have g : 100*((k-1:ℕ):ℝ) ≤ X.card := by exact_mod_cast (show 100*(k-1) ≤ X.card by omega)
    linarith only [g,mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg (α := ℝ) (k-1))]
  linarith only [hh,mul_le_mul_of_nonneg_right (average_dense hu (by omega) ha) hs.le,
    mul_le_mul_of_nonneg_left (trace_cost hk hn hu hc hd hd') hp.le,
    mul_le_mul_of_nonneg_right hx (mul_pos ht hs).le,mul_pos hp (mul_pos ht hs)]

end Furedi.Columns
