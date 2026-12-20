module

public import Erdos643Exact.RectShrink

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The constant and point terms in the rectangular estimate. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral.Rect
variable {V : Type*} [DecidableEq V] {X A I : Finset V} {F H S T : Finset (Finset V)}
    {f g : Finset V → ℝ} {k l i j n : ℕ} {x : V} {a b c d : ℝ}

def lost (H F : Finset (Finset V)) : ℝ :=
  ∑ A ∈ H, ((F.filter (Disjoint A)).card:ℝ)

lemma filtered_value (hn : 9 ≤ X.card) (hu : F ⊆ X.powersetCard 3)
    (ha : A ∈ X.powersetCard 4) (a : ℝ) :
    filtered X F a A = ((F.filter (Disjoint A)).card:ℝ)-
      ((X.card-4).choose 3:ℝ)*avg X 3 F+
      (1-a)*((X.card-4-1).choose 2:ℝ)*pointSum (coeff X 3 F) A := by
  let w := pointSum (coeff X 3 F)
  let T := X.powersetCard 3
  have hp : adj T w A = -((X.card-4-1).choose 2:ℝ)*w A :=
    adj_points (by decide) ha (coeff_sum (by omega) hu)
  have hc : adj T (fun _ => avg X 3 F) A = ((X.card-4).choose 3:ℝ)*avg X 3 F := by
    unfold T
    rw [adj,disjoint_slice,sum_const,card_powersetCard,
      card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2,nsmul_eq_mul]
  have e : adj T (ind F) A = ((F.filter (Disjoint A)).card:ℝ) := by
    unfold adj ind
    rw [← sum_filter,filter_filter]
    have g : T.filter (fun i => Disjoint A i ∧ i ∈ F) = F.filter (Disjoint A) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨hu h.1,h.2,h.1⟩⟩
    rw [g,sum_const,nsmul_eq_mul,mul_one]
  have h : adj T (residual X 3 F) A =
      adj T (ind F) A-adj T (fun _ => avg X 3 F) A-adj T w A := by
    unfold adj residual centered w
    rw [sum_sub_distrib,sum_sub_distrib]
  unfold filtered
  rw [h,hp,e,hc]
  unfold w
  ring

lemma filtered_sum (hn : 9 ≤ X.card) (hu : F ⊆ X.powersetCard 3) (a : ℝ) :
    ∑ A ∈ X.powersetCard 4, filtered X F a A = 0 := by
  have hv := vanish_map 4 (residual_vanish (by decide) (by omega) hu) (by decide)
  have e := hv ∅ (empty_subset _) (by simp)
  simp only [moment,through,empty_subset,filter_true] at e
  unfold filtered
  rw [sum_add_distrib,e,zero_add,← mul_sum]
  have hs := coeff_sum (by omega) hu
  rw [sum_congr rfl (fun A ha => adj_points (by decide : 0 < 3) ha hs),← mul_sum,
    sum_pointSum_slice (by decide),hs,zero_mul,mul_zero,mul_zero]

end Furedi.Spectral.Rect
