module

public import Erdos643Exact.NineGain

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
    {x : V} {n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a d : ℝ}

lemma trace_cap9 (hn : 1301 ≤ X.card)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (hi : ∀ Z ⊆ X, 2*9+1 ≤ Z.card → Z.card < X.card → Upper Z 9)
    (hz : 0.30 ≤ z) (hz' : z ≤ 0.78) (hd : 0 ≤ d)
    (he : pointSum (surplus X.card 9 F) U ≤ z+d) (hT : T ∈ traces X 9 U) :
    ((through F T).card:ℝ) ≤ X.card * (z-0.045+5*d) +
      (5*X.card)*pointSum (surplus X.card 9 F) (T \ U) := by
  obtain ⟨hT,hU⟩ := mem_through.mp hT
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hg : 0 ≤ pointSum (surplus X.card 9 F) (T \ U) :=
    sum_nonneg fun i h' => surplus_nonneg (by omega : 5 ≤ 9) (by omega) (erasure_upper (by omega) hi)
      hu hf hc ((mem_powersetCard.mp hT).1 (mem_sdiff.mp h').1)
  have h₁ : ((through F T).card:ℝ)/X.card ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast through_trace hu hT (by omega))
  have h₂ : pointSum (surplus X.card 9 F) (T \ U) + pointSum (surplus X.card 9 F) U =
      pointSum (surplus X.card 9 F) T := sum_sdiff hU
  have g := chord9 hz hz' (add_nonneg hd hg) h₁ fun h' =>
    (gain_trace9 hn hu hf hc hi hT h').trans (by linarith only [h₂,he])
  rw [div_le_iff₀ hp] at g
  linarith only [g]

theorem density_cap9 (hn : 1301 ≤ X.card)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (hi : ∀ Z ⊆ X, 2*9+1 ≤ Z.card → Z.card < X.card → Upper Z 9)
    (hz : 0.30 ≤ z) (hz' : z ≤ 0.78) (hd : 0 ≤ d) (hs : U ⊆ X) (hU : U.card ≤ 9-1)
    (he : pointSum (surplus X.card 9 F) U ≤ z+d) (ha : Dense X 9 F U a) (ha' : a ≤ 1) :
    a ≤ z-0.003+5*d := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < (traces X 9 U).card := by
    rw [traces,through,card_filter_powersetCard_subset _ _ _ hs hU]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ := sum_le_sum fun T hT => trace_cap9 hn hu hf hc hi hz hz' hd he
    (T := T) hT
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ := surplus_average_at (b := 143) (by decide) (by omega) (by decide) (by omega) (erasure_upper (by omega) hi) hu hf hc hs hU
  rw [Nat.cast_ofNat] at h₂
  have h₃ : a*X.card - 0.007*X.card ≤ a*((X.card-(9-1):ℕ):ℝ) := by
    rw [Nat.cast_sub (show 9-1 ≤ X.card by omega)]
    have hk' : 150*((9-1:ℕ):ℝ) ≤ X.card := by exact_mod_cast (show 150*(9-1) ≤ X.card by omega)
    norm_num at hk' ⊢
    linarith only [show 1200 ≤ (X.card:ℝ) by exact_mod_cast hk',ha']
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  linarith only [mul_pos hp hq,h₁,average_dense hu (by omega) ha,mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_right h₃ hq.le]

theorem degree_gap9 (hn : 1301 ≤ X.card)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (hi : ∀ Z ⊆ X, 2*9+1 ≤ Z.card → Z.card < X.card → Upper Z 9) (hx : x ∈ X) :
    degree F x < 0.30*S X.card 9 ∨ 0.78*S X.card 9 < degree F x := by
  have hp := S_pos (show 9 ≤ X.card by omega)
  by_contra! e
  let a := degree F x / S X.card 9
  have h₁ : 0.30 ≤ a := (le_div_iff₀ hp).mpr e.1
  have h₂ : a ≤ 0.78 := (div_le_iff₀ hp).mpr e.2
  have ha : Dense X 9 F {x} a :=
    (dense_point (by omega) hx).mpr (div_mul_cancel₀ _ hp.ne').le
  have he : pointSum (surplus X.card 9 F) {x} ≤ a+0 := by
    rw [pointSum,sum_singleton,add_zero]
    exact surplus_le (by omega : 5 ≤ 9) (by omega)
  have g := density_cap9 hn hu hf hc hi h₁ h₂ le_rfl (singleton_subset_iff.mpr hx)
    (by rw [card_singleton]; omega) he ha (by linarith)
  linarith only [g]

end Furedi.Small
