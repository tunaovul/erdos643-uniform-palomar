module

public import Erdos643Exact.SevenLines

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform estimates below 521 and pointwise trace estimates from 521 on. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

def uniform7 (n : ℕ) : ℝ := if n ≤ 320 then 0.29 else 0.37

lemma seven_uniform (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hl : ∀ j ∈ X, surplus X.card 7 F j ≤ limit7 X.card)
    (hr : X.card ≤ 520) (hs : U ⊆ X) (hU : U.card ≤ 7-1) :
    ((through F U).card:ℝ) ≤ uniform7 X.card*((through (X.powersetCard 7) U).card:ℝ) := by
  have g (T) (hT : T ∈ X.powersetCard (7-1)) :
      GainLimit X.card (((through F T).card:ℝ)/X.card) (6*limit7 X.card) := by
    apply trace_limit hn hu hf hc hi hT
    obtain ⟨st,ct⟩ := mem_powersetCard.mp hT
    have e := sum_le_card_nsmul T _ _ fun j hj => hl j (st hj)
    rw [nsmul_eq_mul,ct] at e
    norm_num at e
    exact e
  have h₀ : 251 ≤ (X.card:ℝ) := by exact_mod_cast hn
  unfold uniform7
  split
  · rename_i h
    apply uniform_density (t := 0.28) hn hu hs hU
    · intro T ht
      by_contra! e
      have b := line7_0 hn (g T ht) e.le
      rw [limit7,ite_eq_left h] at b
      linarith
    · rw [Nat.cast_sub (show 7-1 ≤ X.card by omega)]
      norm_num
      linarith
  · rename_i h
    apply uniform_density (t := 0.35) hn hu hs hU
    · intro T ht
      by_contra! e
      have b := line7_1 (by omega) (g T ht) e.le
      rw [limit7,ite_eq_right h,ite_eq_left hr] at b
      linarith
    · rw [Nat.cast_sub (show 7-1 ≤ X.card by omega)]
      norm_num
      linarith

lemma seven_trace_avg {g c d : ℝ} (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (he : pointSum (surplus X.card 7 F) U ≤ z+d) (hd : 0 ≤ d)
    (hz : ∀ t e, 0 ≤ e → GainLimit X.card t (z+e) → t ≤ c+g*e)
    (T) (ht : T ∈ traces X 7 U) :
    ((through F T).card:ℝ) ≤ X.card*(c+g*d) +
      (g*X.card)*pointSum (surplus X.card 7 F) (T \ U) := by
  obtain ⟨hT,hU⟩ := mem_through.mp ht
  have hp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hg : 0 ≤ pointSum (surplus X.card 7 F) (T \ U) :=
    sum_nonneg fun i h' => surplus_nonneg (by decide : 5 ≤ 7) (by omega) (erasure_upper (by omega) hi)
      hu hf hc ((mem_powersetCard.mp hT).1 (mem_sdiff.mp h').1)
  have h₂ : pointSum (surplus X.card 7 F) (T \ U) + pointSum (surplus X.card 7 F) U =
      pointSum (surplus X.card 7 F) T := sum_sdiff hU
  have h := hz _ _ (add_nonneg hd hg)
    (trace_limit hn hu hf hc hi hT (by linarith only [he,h₂]))
  rw [div_le_iff₀ hp] at h
  linarith only [h]

end Furedi.Small
