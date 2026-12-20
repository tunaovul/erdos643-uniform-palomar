module

public import Erdos643Exact.RootWeight
public import Erdos643Exact.EightCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-eight quadratic estimates at the scale of a row. -/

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

lemma tangent8 {e L : ℝ} (hu : H ⊆ X.powersetCard 6) (he : 0 ≤ e) (hs : 0 < s)
    (hp : ∀ i ∈ X, degree H i ≤ 1.56*s+e)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ L)
    (hl₀ : 0 ≤ L) (hle : 600 * L ≤ 30 * s) :
    0.8618*(H.card:ℝ) - (3.215*s+1.2*e) ≤
      ((pairs H).card:ℝ)/rootDen (4.9*s+1.6*e) (pairs H).card := by
  have hh := degree_tangent (t := 4.28*s+e) hu hp hl hl₀
  rw [Nat.cast_ofNat] at hh
  have h : (∑ i ∈ X, degree H i ^ 2) ≤
      (2.617*s+e)*H.card + 0.2573*(H.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(4.28*s+e)-(1.56*s+e) by linarith)
    linarith only [hh,mul_le_mul_of_nonneg_right hle (sq_nonneg (H.card:ℝ)),
      show 0 ≤ s^2*H.card by positivity,show 0 ≤ s*e*H.card by positivity,
      show 0 ≤ s*(H.card:ℝ)^2 by positivity,show 0 ≤ e*(H.card:ℝ)^2 by positivity]
  apply root_lower (H := 2.617*s+e) (by positivity) (by positivity) (by norm_num)
    (by positivity) (by positivity)
  · linarith only [pairs_lower hu,h,sq_nonneg (H.card:ℝ)]
  · linarith only [hs,he]
  linarith only [sq_nonneg s,sq_nonneg e,mul_nonneg hs.le he]

lemma scale8 (hn : 601 ≤ n) (_hs : 0 < s) (he : (n:ℝ)*s = n.choose (8-2)) :
    600*((n-2).choose (8-4):ℝ) ≤ 30*s ∧
    2*((8-1:ℕ):ℝ)^2*((n-2).choose (8-4):ℝ) ≤ 4.9*s ∧
    2*((8-1:ℕ):ℝ)^4*((n-3).choose (8-5):ℝ) ≤ 4.9*s := by
  obtain ⟨a,b⟩ := scale_exact (by decide : 5 ≤ 8) (by omega) he
  have hv : 600 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 600 ≤ n-1 by omega)
  have hv' : 599 ≤ ((n-2:ℕ):ℝ) := by exact_mod_cast (show 599 ≤ n-2 by omega)
  have h := mul_le_mul hv hv' (by norm_num) (Nat.cast_nonneg _)
  norm_num only [show 8-1=7 by decide,show (8-2)*(8-3)=30 by decide,
    show (8-2)*(8-3)*(8-4)=120 by decide,Nat.cast_ofNat] at a b ⊢
  have g := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) ((n-2).choose (8-4)))
  have g' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) ((n-3).choose (8-5)))
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,g,g']

end Weighted
end Furedi.Small

