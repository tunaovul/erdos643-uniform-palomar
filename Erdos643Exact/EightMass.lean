module

public import Erdos643Exact.EightWeights

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! First moment under the rank-eight small-degree hypothesis. -/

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

lemma marked_lower8 (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 2*8+1 ≤ Z.card → Z.card < X.card → Upper Z 8)
    (hl : ∀ j ∈ X, degree F j ≤ cutoff8 X.card*S X.card 8)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (8-2)) :
    3.465*(X.card:ℝ)^2*s < massSum X 8 F (den8 X F s) := by
  let f := surplus X.card 8 F
  have hp : ∀ i ∈ X, 0 ≤ f i := fun _ hx => surplus_nonneg (by omega : 5 ≤ 8) (by omega)
    (erasure_upper (by omega) hi) hu hf hc hx
  have g := (scale8 hn hs he).1
  have h₁ : (∑ w ∈ X, ∑ y ∈ X, (0.8618*((col X 8 F w y).card : ℝ) -
      (3.215*s+10.8*s*f w+10.8*s*f y))) ≤ massSum X 8 F (den8 X F s) := by
    unfold massSum
    rw [sum_comm (s := grid X 8)]
    refine sum_le_sum fun w hw => ?_
    rw [sum_comm (s := grid X 8)]
    refine sum_le_sum fun y hy => ?_
    rw [total_mark,den8,ite_eq_left (And.intro hw hy),weight8]
    rw [show 3.215*s+10.8*s*f w+10.8*s*f y = 3.215*s+1.2*extra8 X.card F s w y
      by unfold extra8 f; ring]
    apply tangent8 (X := X) (H := col X 8 F w y) (filter_subset ..)
      (extra_nonneg hn hu hf hc hi hs hw hy) hs _
      (fun _ ha _ hb ne => col_codegree (w := w) (y := y) (F := F)
        (by decide : 4 ≤ 8) ha hb ne) (by positivity) g
    intro i hi'
    have h₂ := column_cap8 hn hu hf hc hi hl hs he hw hy hi'
    unfold extra8
    linarith only [h₂]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h₁
  have h₂ := entries_fine (a := 976) (b := 988) (by decide) (by omega) (by decide) (by omega) hu hc he
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at h₂
  have h₃ : (∑ i ∈ X, f i) ≤ 1 := surplus_sum (by omega : 5 ≤ 8) (by omega) hu hc
  have hx : 601 ≤ (X.card:ℝ) := by exact_mod_cast (show 601 ≤ X.card by omega)
  have hv : (0:ℝ) < X.card := by linarith
  linarith only [h₁,h₂,
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (X.card:ℝ)*s by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ (X.card:ℝ)*s by positivity),
    show 0 < (X.card:ℝ)^2*s by positivity]

end Weighted
end Furedi.Small

