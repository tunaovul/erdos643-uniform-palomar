module

public import Erdos643Exact.LowFive

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Pass from the endpoint comparisons to the analytic assumptions. -/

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

lemma five_interval (hn : 52 ≤ i₀) (h₁ : i₀+1 ≤ X.card) (h₂ : X.card ≤ j₀+1)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hl : ∀ j ∈ X, surplus X.card 5 F j ≤ z₀)
    (hH : 0 ≤ H) (hb : (1-3/(j₀:ℝ))^4 ≤ H)
    (hR : (j₀:ℝ)-2 ≤ R*j₀) (eR : R ≤ 1) (pR : 0 < R)
    (hR' : (j₀:ℝ)-2 ≤ R'*(j₀+1:ℝ)) (eR' : R' ≤ 1) (pR' : 0 ≤ R')
    (ht : InverseTest 5 (1-16/i₀) H z₀ x₀ g)
    (ht' : InverseTest 5 (1-16/i₀) H (4*z₀) y₀ g₀)
    (px : 0 ≤ x₀) (py : 0 ≤ y₀)
    (hc₁ : (x₀+g*(1/((i₀:ℝ)-2)))*(3*R^2) ≤ u)
    (hc₂ : y₀*6*R ≤ l*i₀)
    (hr : ScoreTest 3 a t J u l c b₀ m B L r) (hj : FiveJoint a t l Y) (ha : 1 ≤ a)
    (hI : I ≤ (1-3/(i₀:ℝ))^2*5) (hK : R'^3*((i₀:ℝ)+1) ≤ K*i₀)
    (hm : 2*r*(3*R^2*g) < (c*I-L-K/J-J*Y)*i₀) : False := by
  have ih : (X.card:ℝ) ≤ (j₀:ℝ)+1 := by exact_mod_cast h₂
  apply low5 hn h₁ hu hf hc hi hl hH (five_H (by omega) h₂ (by omega) hb) _ eR pR _ pR'
    ht ht' px py hc₁ hc₂ hr hj ha hI hK hm
  · linarith only [hR,mul_nonneg (sub_nonneg.mpr eR) (sub_nonneg.mpr ih)]
  · linarith only [hR',mul_nonneg (sub_nonneg.mpr eR') (sub_nonneg.mpr ih)]

end Weighted
end Furedi.Small
