module

public import Erdos643Exact.SixCross

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! All combinatorial assumptions for the rank-six low test in one rule. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {A B i : ℕ} {x₀ y₀ H g h₀ p u l c b₀ L z : ℝ}

lemma low6 (hn : 74 ≤ i+1) (hn' : i+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hl : ∀ j ∈ X, surplus X.card 6 F j ≤ z)
    (hH : 0 ≤ H) (hb : ((X.card-(6-1)).choose (6-1):ℝ) ≤ H*S X.card 6)
    (ht : InverseTest 6 (1-25/i) H z x₀ g)
    (ht' : InverseTest 6 (1-25/i) H (4*z) y₀ h₀)
    (hc₁ : x₀+g*(2/((i:ℝ)-2)) ≤ u/4)
    (hc₂ : y₀+h₀*(1/((i:ℝ)-3)) ≤ p)
    (hp : 0 ≤ p) (hl₀ : 0 ≤ l) (hl₁ : 12*p ≤ l*i)
    (hr : RootTest (6-2) a 1.6 u l c b₀ L)
    (he : 50*l ≤ a) (he' : 30000 ≤ a*i*((i:ℝ)-1))
    (h₁ : 1000*A ≤ B*B) (h₂ : B ≤ 1000) (h₃ : B*(i+1) ≤ 1000*(i+1-5))
    (hm : 2.4*(4*g) < (c*(A/1000*6)-L-3.465)*((i:ℝ)+1)) : False := by
  have hv : (i:ℝ) ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show i ≤ X.card-1 by omega)
  have hv' : (i:ℝ)-1 ≤ ((X.card-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ X.card),Nat.cast_one] at hv
    rw [Nat.cast_sub (by omega : 2 ≤ X.card),Nat.cast_ofNat]
    linarith
  have ip : 73 ≤ (i:ℝ) := by exact_mod_cast (show 73 ≤ i by omega)
  have ih : (i:ℝ)+1 ≤ X.card := by exact_mod_cast hn'
  have gt : TraceGain X F 6 (1-25/i) H := by
    apply trace_gain (by decide) (by omega) hu hf hc hi hb
    norm_num only [show 6-1=5 by decide,Nat.cast_ofNat,sub_sub_cancel]
    have : (0:ℝ) < i := by linarith
    field_simp
    linarith
  have pt := density_triple (by decide : 5 ≤ 6) (by omega) hu hf hc hi gt hH hl
    (d := 2/((i:ℝ)-2)) (by
      rw [Nat.cast_sub (show 3 ≤ X.card by omega)]
      norm_num
      have : 0 < (i:ℝ)-2 := by linarith
      field_simp
      linarith) ht hc₁
  have pq := density_quad (by decide : 5 ≤ 6) (by omega) hu hf hc hi gt hH hl
    (d := 1/((i:ℝ)-3)) (by
      rw [Nat.cast_sub (show 4 ≤ X.card by omega)]
      norm_num
      have : 0 < (i:ℝ)-3 := by linarith
      field_simp
      linarith) ht' hc₂ hp
  let s := (X.card.choose (6-2) : ℝ) / X.card
  have hn₀ : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hn₀
  have eq : (X.card:ℝ)*s = X.card.choose (6-2) := by unfold s; field_simp
  obtain ⟨z₁,z₂⟩ := scale_exact (by decide : 5 ≤ 6) (by omega) eq
  norm_num only [show (6-2)*(6-3)=12 by decide,show (6-2)*(6-3)*(6-4)=24 by decide,
    Nat.cast_ofNat] at z₁ z₂
  have ha := hr.pa
  have hg := ht.1
  have hB : B*X.card ≤ 1000*(X.card-(6-1)) := by
    have g := Nat.mul_le_mul_right (X.card-(i+1)) h₂
    rw [Nat.mul_sub] at g
    omega
  have en := entries_fine (by decide : 4 ≤ 6) (by omega) h₁ hB hu hc eq
  rw [Nat.cast_ofNat] at en
  refine moment6 (I := A/1000*6) (by omega) hu hf hc hi hs eq hr hg hl₀ pt ?_ ?_ ?_ he ?_
  · refine pq.mono ?_
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i by linarith)
    linarith only [mul_le_mul_of_nonneg_left hv
        (show 0 ≤ p*((X.card-2).choose (6-4):ℝ) by positivity),
      mul_le_mul_of_nonneg_right hl₁ hs.le,congrArg (fun t => p*t) z₁]
  · linarith only [en]
  · have hpos : 0 < c*(A/1000*6)-L-3.465 :=
      pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hm) (by positivity)
    exact hm.trans_le (mul_le_mul_of_nonneg_left ih hpos.le)
  norm_num only [show 6-1=5 by decide,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ)*((i:ℝ)-1) from mul_pos (by linarith) (by linarith))
  have vv := mul_le_mul hv hv' (by linarith) (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right vv
    (Nat.cast_nonneg (α := ℝ) ((X.card-3).choose (6-5))),z₂,
    mul_le_mul_of_nonneg_right he' hs.le]

end Weighted
end Furedi.Small
