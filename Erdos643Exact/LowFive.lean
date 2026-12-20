module

public import Erdos643Exact.FiveMoment

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A rank-five low-degree certificate. -/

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

variable {A B J P L c d m Z e u l g b₀ : ℝ}

variable {i₀ j₀ : ℕ} {I K R R' Y r z₀ x₀ y₀ H g₀ : ℝ}

lemma low5 (hn : 52 ≤ i₀) (h₁ : i₀+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hl : ∀ j ∈ X, surplus X.card 5 F j ≤ z₀)
    (hH : 0 ≤ H) (hb : ((X.card-(5-1)).choose (5-1):ℝ) ≤ H*S X.card 5)
    (hR : (X.card:ℝ)-3 ≤ R*(X.card-1:ℝ)) (eR : R ≤ 1) (pR : 0 < R)
    (hR' : (X.card:ℝ)-3 ≤ R'*X.card) (pR' : 0 ≤ R')
    (ht : InverseTest 5 (1-16/i₀) H z₀ x₀ g)
    (ht' : InverseTest 5 (1-16/i₀) H (4*z₀) y₀ g₀)
    (px : 0 ≤ x₀) (py : 0 ≤ y₀)
    (hc₁ : (x₀+g*(1/((i₀:ℝ)-2)))*(3*R^2) ≤ u)
    (hc₂ : y₀*6*R ≤ l*i₀)
    (hr : ScoreTest 3 a t J u l c b₀ m B L r) (hj : FiveJoint a t l Y) (ha : 1 ≤ a)
    (hI : I ≤ (1-3/(i₀:ℝ))^2*5) (hK : R'^3*((i₀:ℝ)+1) ≤ K*i₀)
    (hm : 2*r*(3*R^2*g) < (c*I-L-K/J-J*Y)*i₀) : False := by
  have hv : (i₀:ℝ) ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show i₀ ≤ X.card-1 by omega)
  have ip : 52 ≤ (i₀:ℝ) := by exact_mod_cast hn
  have ih : (i₀:ℝ)+1 ≤ X.card := by exact_mod_cast h₁
  have gt : TraceGain X F 5 (1-16/i₀) H := by
    apply trace_gain (by decide) (by omega) hu hf hc hi hb
    norm_num only [show 5-1=4 by decide,Nat.cast_ofNat,sub_sub_cancel]
    have : (0:ℝ) < i₀ := by linarith
    field_simp
    linarith
  have pt := density_triple (by decide : 5 ≤ 5) (by omega) hu hf hc hi gt hH hl
    (d := 1/((i₀:ℝ)-2)) (by
      rw [Nat.cast_sub (show 3 ≤ X.card by omega)]
      norm_num
      have : 0 < (i₀:ℝ)-2 := by linarith
      field_simp
      linarith) ht le_rfl
  have pq := exact_quad (by decide : 5 ≤ 5) (by omega) hu hf hc hi gt hH hl
    (d := 0) (by norm_num) ht' (le_of_eq (by rw [mul_zero,add_zero] : y₀+g₀*0=y₀))
  let s := (X.card.choose 3 : ℝ) / X.card
  have hn₀ : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hn₀
  have eq : (X.card:ℝ)*s = X.card.choose 3 := by unfold s; field_simp
  obtain ⟨rf,lf⟩ := five_factors (by omega) eq (i := (i₀:ℝ)) (by linarith) hR eR
  obtain ⟨en,gr⟩ := five_grid hn h₁ hu hc eq hs hR' pR' hI hK
  refine moment5 hn h₁ hu hf hc hi hs eq hr ht.1 pt ?_ ?_ en gr hj ha (by positivity) rf hc₁ hm
  · refine pq.mono ?_
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i₀ by linarith)
    norm_num only [show 5-4=1 by decide]
    linarith only [mul_le_mul_of_nonneg_left lf py,mul_le_mul_of_nonneg_right hc₂ hs.le]
  have := ht.1
  have : 0 < (i₀:ℝ)-2 := by linarith
  positivity

end Weighted
end Furedi.Small
