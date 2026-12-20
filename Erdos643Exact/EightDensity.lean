module

public import Erdos643Exact.EightGain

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

variable {a d u v b c g L : ℝ} {q : ℕ}

structure TraceCap (n : ℕ) (z c g : ℝ) : Prop where
  bound : ∀ t d : ℝ, 0 ≤ d → t ≤ 1 →
    (0.23 ≤ t → gain8 0.918 0.014 1.002 t ≤ z+d) →
    (1501 ≤ n → 0.23 ≤ t → gain8 0.967 0.006 1.001 t ≤ z+d) →
    t ≤ c + g*d


lemma trace_cap8 (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 2*8+1 ≤ Z.card → Z.card < X.card → Upper Z 8)
    (hz : TraceCap X.card z c g) (hd : 0 ≤ d)
    (he : pointSum (surplus X.card 8 F) U ≤ z+d) (hT : T ∈ traces X 8 U) :
    ((through F T).card:ℝ) ≤ X.card * (c+g*d) +
      (g*X.card)*pointSum (surplus X.card 8 F) (T \ U) := by
  obtain ⟨hT,hU⟩ := mem_through.mp hT
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hg : 0 ≤ pointSum (surplus X.card 8 F) (T \ U) :=
    sum_nonneg fun i h' => surplus_nonneg (by omega : 5 ≤ 8) (by omega) (erasure_upper (by omega) hi)
      hu hf hc ((mem_powersetCard.mp hT).1 (mem_sdiff.mp h').1)
  have h₁ : ((through F T).card:ℝ)/X.card ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast through_trace hu hT (by omega))
  have h₂ : pointSum (surplus X.card 8 F) (T \ U) + pointSum (surplus X.card 8 F) U =
      pointSum (surplus X.card 8 F) T := sum_sdiff hU
  have hc' := hz.bound _ _ (add_nonneg hd hg) h₁
  have e : 601 ≤ (X.card:ℝ) := by exact_mod_cast hn
  have b₁ : 0.23 ≤ ((through F T).card:ℝ)/X.card →
      gain8 0.918 0.014 1.002 (((through F T).card:ℝ)/X.card) ≤ z+(d+pointSum (surplus X.card 8 F) (T \ U)) := by
    intro h'
    apply (gain_trace8 hn _ _ (by norm_num) _ hu hf hc hi hT h').trans
    · linarith only [h₂,he]
    · rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one]
      linarith
    · linarith
    · linarith
  specialize hc' b₁ (by
    intro h h'
    have e' : 1501 ≤ (X.card:ℝ) := by exact_mod_cast h
    apply (gain_trace8 hn _ _ (by norm_num) _ hu hf hc hi hT h').trans
    · linarith only [h₂,he]
    · rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one]
      linarith
    · linarith
    · linarith)
  rw [div_le_iff₀ hp] at hc'
  linarith only [hc']

theorem density_cap8 (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 2*8+1 ≤ Z.card → Z.card < X.card → Upper Z 8)
    (hz : TraceCap X.card z c g) (hd : 0 ≤ d) (hs : U ⊆ X) (hU : U.card ≤ 8-1)
    (he : pointSum (surplus X.card 8 F) U ≤ z+d) (ha : Dense X 8 F U a) (ha' : a ≤ 1)
    (hq₀ : 0 < q) (hq' : q*8 ≤ X.card-U.card) (hg : 0 ≤ g)
    (hL : 7 ≤ L*X.card) :
    a ≤ c+g*d+g/q+L := by
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < (traces X 8 U).card := by
    rw [traces,through,card_filter_powersetCard_subset _ _ _ hs hU]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ := sum_le_sum fun T hT => trace_cap8 hn hu hf hc hi hz hd he
    (T := T) hT
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ := surplus_average_at (b := q) (by decide) (by omega) hq₀ hq' (erasure_upper (by omega) hi) hu hf hc hs hU
  have h₃ : a*X.card - L*X.card ≤ a*((X.card-(8-1):ℕ):ℝ) := by
    rw [Nat.cast_sub (show 8-1 ≤ X.card by omega)]
    norm_num
    linarith only [hL,ha']
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  have e := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg hp.le)
  rw [show g*X.card*((traces X 8 U).card/(q:ℝ)) = (g/q)*(X.card*(traces X 8 U).card:ℝ)
    by ring] at e
  linarith only [h₁,average_dense hu (by omega) ha,e,mul_le_mul_of_nonneg_right h₃ hq.le]

end Furedi.Small
