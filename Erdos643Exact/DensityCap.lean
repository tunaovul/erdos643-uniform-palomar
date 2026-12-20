module

public import Erdos643Exact.TraceGain

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Density through a prescribed set, and the gap for singleton degrees. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a d : ℝ}

lemma trace_cap (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hz : 0.24 ≤ z) (hz' : z ≤ 0.8) (hd : 0 ≤ d)
    (he : pointSum (surplus X.card k F) U ≤ z+d) (hT : T ∈ traces X k U) :
    ((through F T).card:ℝ) ≤ X.card * (z-0.025+4*d) +
      (4*X.card)*pointSum (surplus X.card k F) (T \ U) := by
  obtain ⟨_,h,_⟩ := tail_space hk ht hn
  obtain ⟨hT,hU⟩ := mem_through.mp hT
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hg : 0 ≤ pointSum (surplus X.card k F) (T \ U) :=
    sum_nonneg fun i h' => surplus_nonneg (by omega : 5 ≤ k) (by omega) (erasure_upper (by omega) hi)
      hu hf hc ((mem_powersetCard.mp hT).1 (mem_sdiff.mp h').1)
  have h₁ : ((through F T).card:ℝ)/X.card ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast through_trace hu hT (by omega))
  have h₂ : pointSum (surplus X.card k F) (T \ U) + pointSum (surplus X.card k F) U =
      pointSum (surplus X.card k F) T := sum_sdiff hU
  have g := chord hz hz' (add_nonneg hd hg) h₁ fun h' =>
    (gain_trace hk ht hn hu hf hc hi hT h').trans (by linarith only [h₂,he])
  rw [div_le_iff₀ hp] at g
  linarith only [g]

theorem density_cap (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hz : 0.24 ≤ z) (hz' : z ≤ 0.8) (hd : 0 ≤ d) (hs : U ⊆ X) (hU : U.card ≤ k-1)
    (he : pointSum (surplus X.card k F) U ≤ z+d) (ha : Dense X k F U a) (ha' : a ≤ 1) :
    a ≤ z-0.005+4*d := by
  obtain ⟨_,h,_⟩ := tail_space hk ht hn
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < (traces X k U).card := by
    rw [traces,through,card_filter_powersetCard_subset _ _ _ hs hU]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ := sum_le_sum fun T hT => trace_cap hk ht hn hu hf hc hi hz hz' hd he
    (T := T) hT
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ := surplus_average hk (by omega) (erasure_upper (by omega) hi) hu hf hc hs hU
  have h₃ : a*X.card - 0.004*X.card ≤ a*((X.card-(k-1):ℕ):ℝ) := by
    rw [Nat.cast_sub (show k-1 ≤ X.card by omega)]
    have hk' : 250*((k-1:ℕ):ℝ) ≤ X.card := by exact_mod_cast (show 250*(k-1) ≤ X.card by omega)
    linarith only [hk',mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) (k-1))]
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  linarith only [h₁,average_dense hu (by omega) ha,mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_right h₃ hq.le]

theorem degree_gap (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) (hx : x ∈ X) :
    degree F x < 0.24*S X.card k ∨ 0.8*S X.card k < degree F x := by
  obtain ⟨_,h,_⟩ := tail_space hk ht hn
  have hp := S_pos (show k ≤ X.card by omega)
  by_contra! e
  let a := degree F x / S X.card k
  have h₁ : 0.24 ≤ a := (le_div_iff₀ hp).mpr e.1
  have h₂ : a ≤ 0.8 := (div_le_iff₀ hp).mpr e.2
  have ha : Dense X k F {x} a :=
    (dense_point (by omega) hx).mpr (div_mul_cancel₀ _ hp.ne').le
  have he : pointSum (surplus X.card k F) {x} ≤ a+0 := by
    rw [pointSum,sum_singleton,add_zero]
    exact surplus_le (by omega : 5 ≤ k) (by omega)
  have g := density_cap hk ht hn hu hf hc hi h₁ h₂ le_rfl (singleton_subset_iff.mpr hx)
    (by rw [card_singleton]; omega) he ha (by linarith)
  linarith only [g]

end Furedi.Small
