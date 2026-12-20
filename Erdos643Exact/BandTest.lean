module

public import Erdos643Exact.BandAverage

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A single rank-five intermediate degree test. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

namespace Middle
variable {N w u : ℕ} {R D M b t y d e q B C Z I L P : ℝ}

variable {i : ℕ} {l r : ℝ}

lemma Band.test (h : Band i l r C d Z B) (hi₀ : 105 ≤ i) (h₁ : i+1 ≤ X.card)
    (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hl : l*S X.card 5 ≤ degree F x) (hr : degree F x ≤ r*S X.card 5) : False := by
  have hn : 106 ≤ X.card := by omega
  have ip : (i:ℝ) ≤ ((X.card-1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have ip' : (i:ℝ)-3 ≤ ((X.card-4:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one] at ip
    rw [Nat.cast_sub (show 4 ≤ X.card by omega),Nat.cast_ofNat]
    linarith only [ip]
  have e := degree_outside F x
  rw [hc,bound,Nat.cast_add,← S] at e
  refine band_average hn hx hu hc rfl rfl rfl h.pd
    (h.pcost.trans (mul_le_mul_of_nonneg_left ip h.pc.le)) ?_
  intro T ht
  obtain ⟨m,hw,hm,ha⟩ := trace_incidence (by decide : 4 ≤ 5) (by omega) hx hu hf hc hi ht
  refine h.line (M := m) (by omega) (S_pos (by omega)) (star_power (by omega)) hw
    (by exact_mod_cast hm) (by positivity) (sum_nonneg fun _ _ => degree_nonneg ..)
    (h.scale.trans (mul_le_mul_of_nonneg_left ip' h.pb.le)) ?_ ?_ ?_
  · unfold pointSum degree
    rw [← Nat.cast_sum]
    exact_mod_cast ha
  · linarith only [hr,e,Nat.cast_nonneg (α := ℝ) ((X.card-1)/5)]
  linarith only [hl,e,small_rest hn]

end Middle
end Furedi.Small
