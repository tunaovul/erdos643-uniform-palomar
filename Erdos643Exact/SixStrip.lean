module

public import Erdos643Exact.GainStrip

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-six tail parameters and the two middle-degree tests. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {v t d H : ℝ}

def stripH (n : ℕ) : ℝ := if n ≤ 750 then 0.975 else 1

lemma strip_gain6 (hn : 458 ≤ X.card)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6) :
    TraceGain X F 6 (1-25/((X.card-1:ℕ):ℝ)) (stripH X.card) := by
  apply trace_gain (by decide) (by omega) hu hf hc hi
  · unfold S stripH
    rw [show X.card-(6-1)=X.card-1-4 by omega]
    split
    · rename_i h
      apply binom_upper (a := 745/749) (by omega) (by omega) _ (by norm_num)
      norm_num
      linarith only [show ((X.card-1:ℕ):ℝ) ≤ 749 by exact_mod_cast
        (show X.card-1 ≤ 749 by omega)]
    rw [one_mul]
    exact Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le ..))
  have h : (0:ℝ) < ((X.card-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  norm_num [div_mul_cancel₀ _ h.ne']

lemma six_lines (hn : 458 ≤ n) (he : 0 ≤ d)
    (h : Gain 6 (1-25/((n-1:ℕ):ℝ)) (stripH n) t (z-5/((n-1:ℕ):ℝ)+d)) :
    (0.37 ≤ z → z ≤ 0.60 → t ≤ z-0.023+2.2*d) ∧
    (0.60 ≤ z → z ≤ 0.72 → t ≤ z-0.015+4.1*d) := by
  unfold stripH at h
  split at h
  · have hl : 457 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 457 ≤ n-1 by omega)
    have hv : 20/((n-1:ℕ):ℝ) ≤ 0.044 := by rw [div_le_iff₀ (by linarith)]; linarith
    have g : Gain 6 0.956 0.975 t (z+d) :=
      ⟨h.1,fun e => by
        have hh := h.2 e
        simp only [div_eq_mul_inv] at hh hv
        linarith only [hh,hv]⟩
    constructor <;> intro a b <;> apply gain_strip (by decide) _ _ _ _ _ _ _ _ a b he g
      <;> norm_num [price]
  · have hl : 750 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 750 ≤ n-1 by omega)
    have hv : 20/((n-1:ℕ):ℝ) ≤ 0.027 := by rw [div_le_iff₀ (by linarith)]; linarith
    have g : Gain 6 0.973 1 t (z+d) :=
      ⟨h.1,fun e => by
        have hh := h.2 e
        simp only [div_eq_mul_inv] at hh hv
        linarith only [hh,hv]⟩
    constructor <;> intro a b <;> apply gain_strip (by decide) _ _ _ _ _ _ _ _ a b he g
      <;> norm_num [price]

end Furedi.Small
