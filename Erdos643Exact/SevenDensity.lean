module

public import Erdos643Exact.SevenGain

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform and averaged bounds from the trace gain. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a c d g L t u v b : ℝ} {q : ℕ}

def GainLimit (n : ℕ) (t z : ℝ) :=
  t ≤ 1 ∧ (0.25 ≤ t → ∀ u v b : ℝ, 36 ≤ (1-u)*((n-1:ℕ):ℝ) → 7 ≤ v*n →
    v ≤ 0.028 → n ≤ b*((n:ℝ)-1) → gain7 u v b t ≤ z)

lemma trace_limit (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hT : T ∈ X.powersetCard (7-1)) (hz : pointSum (surplus X.card 7 F) T ≤ z) :
    GainLimit X.card (((through F T).card:ℝ)/X.card) z := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  exact ⟨(div_le_one hp).mpr (by exact_mod_cast through_trace hu hT (by omega)),
    fun h _ _ _ e f g l => (gain_trace7 hn e f g l hu hf hc hi hT h).trans hz⟩

lemma uniform_density (hn : 251 ≤ X.card) (hu : F ⊆ X.powersetCard 7)
    (hs : U ⊆ X) (hU : U.card ≤ 7-1)
    (ht : ∀ T ∈ X.powersetCard (7-1), ((through F T).card:ℝ)/X.card ≤ t)
    (he : t*X.card ≤ a*((X.card-(7-1):ℕ):ℝ)) :
    ((through F U).card:ℝ) ≤ a*((through (X.powersetCard 7) U).card:ℝ) := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  let m := ((through (X.powersetCard 7) U).card:ℝ)
  have hm : 0 < m := by
    unfold m through
    rw [card_filter_powersetCard_subset _ _ _ hs (by omega)]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let y := ((through F U).card:ℝ)/m
  have h : Dense X 7 F U y := (div_mul_cancel₀ _ hm.ne').le
  have g := average_dense hu (by decide) h
  have g' := sum_le_card_nsmul (traces X 7 U) (fun T => ((through F T).card:ℝ)) _
    fun T hT => (div_le_iff₀ hp).mp (ht T (mem_through.mp hT).1)
  rw [nsmul_eq_mul] at g'
  have hq : (0:ℝ) < (traces X 7 U).card := by
    rw [traces,through,card_filter_powersetCard_subset _ _ _ hs hU]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply (div_le_iff₀ hm).mp
  change y ≤ a
  apply le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr (show 0 < X.card-(7-1) by omega)) hq)
  linarith only [g,g',mul_le_mul_of_nonneg_right he hq.le]

theorem density_cap7 (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hs : U ⊆ X) (hU : U.card ≤ 7-1)
    (ha : Dense X 7 F U a) (ha' : a ≤ 1)
    (ht : ∀ T ∈ traces X 7 U, ((through F T).card:ℝ) ≤ X.card*c +
      (g*X.card)*pointSum (surplus X.card 7 F) (T \ U))
    (hq₀ : 0 < q) (hq' : q*7 ≤ X.card-U.card) (hg : 0 ≤ g)
    (hL : 6 ≤ L*X.card) :
    a ≤ c+g/q+L := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < (traces X 7 U).card := by
    rw [traces,through,card_filter_powersetCard_subset _ _ _ hs hU]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ := sum_le_sum ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ := surplus_average_at (b := q) (by decide) (by omega) hq₀ hq' (erasure_upper (by omega) hi) hu hf hc hs hU
  have h₃ : a*X.card - L*X.card ≤ a*((X.card-(7-1):ℕ):ℝ) := by
    rw [Nat.cast_sub (show 7-1 ≤ X.card by omega)]
    norm_num
    linarith only [hL,ha']
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  have e := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg hp.le)
  rw [show g*X.card*((traces X 7 U).card/(q:ℝ)) = (g/q)*(X.card*(traces X 7 U).card:ℝ)
    by ring] at e
  linarith only [h₁,average_dense hu (by omega) ha,e,mul_le_mul_of_nonneg_right h₃ hq.le]

end Furedi.Small

