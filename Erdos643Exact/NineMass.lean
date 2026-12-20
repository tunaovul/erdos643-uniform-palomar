module

public import Erdos643Exact.NineLower

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-nine lower bound on the sum of weighted counts. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

lemma marked_lower9 (hn : 1301 ≤ X.card)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (hi : ∀ Z ⊆ X, 2*9+1 ≤ Z.card → Z.card < X.card → Upper Z 9)
    (hl : ∀ j ∈ X, degree F j ≤ 0.30*S X.card 9)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (9-2)) :
    3.75*(X.card:ℝ)^2*s < massSum X 9 F (11*s) := by
  let f := surplus X.card 9 F
  have hp : ∀ i ∈ X, 0 ≤ f i := fun _ hx => surplus_nonneg (by omega : 5 ≤ 9) (by omega)
    (erasure_upper (by omega) hi) hu hf hc hx
  have g := (scale9 hn hs he).1
  have h₁ : (∑ w ∈ X, ∑ y ∈ X, (0.77*((col X 9 F w y).card : ℝ) -
      (2.98*s+35*s*f w+35*s*f y))) ≤ massSum X 9 F (11*s) := by
    unfold massSum
    rw [sum_comm (s := grid X 9)]
    refine sum_le_sum fun w hw => ?_
    rw [sum_comm (s := grid X 9)]
    refine sum_le_sum fun y hy => ?_
    rw [total_mark,add_assoc]
    apply tangent9 (X := X) (H := col X 9 F w y) (filter_subset ..) (by have := hp w hw; have := hp y hy; positivity)
      (by positivity) _ (fun _ ha _ hb ne => col_codegree (w := w) (y := y) (F := F) (by decide : 4 ≤ 9) ha hb ne) (by positivity) g
    intro i hi'
    have h₂ := column_cap9 hn hu hf hc hi hl hs he hw hy hi'
    unfold f
    linarith only [h₂]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h₁
  have h₂ := entries_factor (a := 98) (b := 992) (by decide) (by omega) (by decide) (by omega) hu hc he
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at h₂
  have h₃ : (∑ i ∈ X, f i) ≤ 1 := surplus_sum (by omega : 5 ≤ 9) (by omega) hu hc
  have hx : 1301 ≤ (X.card:ℝ) := by exact_mod_cast (show 1301 ≤ X.card by omega)
  have hv : (0:ℝ) < X.card := by linarith
  linarith only [h₁,h₂,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (X.card:ℝ)*9*s by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ (X.card:ℝ)*9*s by positivity),
    show 0 < (X.card:ℝ)^2*s by positivity]

end Furedi.Small
