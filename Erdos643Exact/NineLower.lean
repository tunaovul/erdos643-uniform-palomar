module

public import Erdos643Exact.NineCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lower moment with a tangent at (4.55s + excess) in a column. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}


lemma tangent9 {e L : ℝ} (hu : H ⊆ X.powersetCard 7) (he : 0 ≤ e) (hs : 0 < s)
    (hp : ∀ i ∈ X, degree H i ≤ 2.1*s+e)
    (hl : ∀ i ∈ X, ∀ j ∈ X, j ≠ i → degree (H.filter (i ∈ ·)) j ≤ L)
    (hl₀ : 0 ≤ L) (hle : 1300 * L ≤ 42 * s) :
    0.77*(H.card:ℝ) - (2.98*s+e) ≤ ((pairs H).card:ℝ) / denom (11*s) H := by
  have hh := degree_tangent (t := 4.55*s+e) hu hp hl hl₀
  rw [Nat.cast_ofNat] at hh
  have h : (∑ i ∈ X, degree H i ^ 2) ≤
      (2.96*s+e)*H.card + 0.23*(H.card:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(4.55*s+e)-(2.1*s+e) by linarith)
    linarith only [hh,mul_le_mul_of_nonneg_right hle (sq_nonneg (H.card:ℝ)),
      show 0 ≤ s^2*H.card by positivity,show 0 ≤ s*e*H.card by positivity,
      show 0 ≤ s*(H.card:ℝ)^2 by positivity,show 0 ≤ e*(H.card:ℝ)^2 by positivity]
  rw [le_div_iff₀ (denom_pos (by positivity) H)]
  rcases le_or_gt (H.card:ℝ) (0.4*(11*s)) with hm|hm
  · rw [denom,max_eq_right hm]
    linarith only [pairs_lower hu,h,sq_nonneg ((H.card:ℝ)-4.123*s),
      sq_nonneg s,mul_le_mul_of_nonneg_left hm he,
      mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) H.card)]
  · rw [denom,max_eq_left hm.le]
    linarith only [pairs_lower hu,h,mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) H.card)]

lemma scale9 (hn : 1301 ≤ n) (_hs : 0 < s) (he : (n:ℝ)*s = n.choose (9-2)) :
    1300*((n-2).choose (9-4):ℝ) ≤ 42*s ∧
    5*((9-1:ℕ):ℝ)^2*((n-2).choose (9-4):ℝ) ≤ 11*s ∧
    2*((9-1:ℕ):ℝ)^4*((n-3).choose (9-5):ℝ) ≤ 11*s := by
  obtain ⟨a,b⟩ := scale_exact (by decide : 5 ≤ 9) (by omega) he
  have hv : 1300 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 1300 ≤ n-1 by omega)
  have hv' : 1299 ≤ ((n-2:ℕ):ℝ) := by exact_mod_cast (show 1299 ≤ n-2 by omega)
  have h := mul_le_mul hv hv' (by norm_num) (Nat.cast_nonneg _)
  norm_num only [show 9-1=8 by decide,show (9-2)*(9-3)=42 by decide,
    show (9-2)*(9-3)*(9-4)=210 by decide,Nat.cast_ofNat] at a b ⊢
  have g := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) ((n-2).choose (9-4)))
  have g' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) ((n-3).choose (9-5)))
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,g,g']

end Furedi.Small
