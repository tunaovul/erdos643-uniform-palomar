module

public import Erdos643Exact.MarkTest

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The last three direct cap tests and the rank-six ratios. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma J_six : J 6 = 462 := by
  rw [J,← fastChoose_eq,show fastChoose (2*6-1) 6 = 462 by decide +kernel]
  norm_num

lemma six_P (hn : 6 ≤ n) : 2772*P n 6 = ((n:ℝ)-6)*S n 6 := by
  have p := P_formula (by decide : 1 ≤ 6) hn
  rw [J_six,Nat.cast_ofNat] at p
  linarith only [p]

lemma six_SD {a b c : ℕ} (ha : 12 ≤ a) (hn : a ≤ n)
    (he : c*fastChoose (a-1) 5 ≤ b*fastChoose (a-1-6) 5) :
    (c:ℝ)*S n 6 ≤ b*D n 6 := by
  rw [fastChoose_eq,fastChoose_eq] at he
  induction n, hn using Nat.le_induction with
  | base =>
    unfold S D
    exact_mod_cast he
  | succ n hn ih =>
    have hd := D_pos (show 2*6 ≤ n by omega)
    have hd' := D_pos (show 2*6 ≤ n+1 by omega)
    have h := (div_le_div_iff₀ hd' hd).mp (S_D_anti (by decide) (by omega))
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) c),
      mul_le_mul_of_nonneg_right ih hd'.le]


lemma six_cap_end (hl : 71 ≤ X.card) (hr : X.card ≤ 73)
    (hi : ∀ i ∈ X, Upper (X.erase i) 6) : Centre X 6 := by
  have e : singleCap X.card 6 4 = true := by interval_cases X.card <;> decide +kernel
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have hs := singleCap_sound (by decide) (by omega) hi hx hu hf hc hm e
  exact collision_finish (by decide) (by omega) hx hu hf hc hs (by decide)
    (high_bound (a := 4) (l := 19) (by omega) hx hu hf hc hs (by decide) (by decide)
      (by omega) (by omega) (by decide +kernel)) (by omega)

end Furedi.Small

