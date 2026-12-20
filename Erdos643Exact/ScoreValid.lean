module

public import Erdos643Exact.ScoreTest

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Symmetric weights for the score test. -/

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

variable {r : ℝ} {f : V → ℝ}

lemma score_valid (hr : ScoreTest (k-2) a t J u l c b₀ m B L r) (hg : 0 ≤ g)
    (hp : ∀ w ∈ X, 0 ≤ f w)
    (hl : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X k F w y) i ≤ u*s+extra g s f w y)
    (hs : 0 < s) :
    Valid X k F (denRoot X k F a t g s f) (a*s) t := by
  have ha := hr.pa
  have ht := hr.pt
  have g₀ (w y : V) (h : w ∈ X ∧ y ∈ X) : a*s ≤ wtRoot X k F a t g s f w y :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ht.le
      (mul_nonneg (mul_nonneg hg hs.le) (add_nonneg (hp w h.1) (hp y h.2))))) (le_max_right ..)
  refine ⟨?_,by positivity,ht,?_,?_,?_⟩
  · intro i j
    simp only [denRoot,wtRoot,extra,col_comm X k F i j,and_comm (a := i ∈ X),
      add_comm (f i)]
  · intro i j
    unfold denRoot
    split
    · exact g₀ _ _ ‹_›
    exact le_max_left ..
  · intro i j
    unfold denRoot
    split
    · exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left ..) _)
    have h := card_le_card (show pairs (col X k F i j) ⊆ col X k F i j ×ˢ col X k F i j from
      filter_subset ..)
    rw [card_product,← sq] at h
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_pow] at h'
    apply h'.trans (pow_le_pow_left₀ (by positivity) _ _)
    exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left ..)) (le_max_right ..)
  · intro i j l
    unfold denRoot
    split
    · rename_i h
      apply le_trans _ (le_max_right ..)
      have e : 0 ≤ extra g s f i j := mul_nonneg (mul_nonneg hg hs.le)
        (add_nonneg (hp i h.1) (hp j h.2))
      by_cases hl' : l ∈ X
      · linarith only [mul_le_mul_of_nonneg_left (hl i h.1 j h.2 l hl') ht.le,
          mul_le_mul_of_nonneg_right hr.fixed hs.le]
      have e' : (col X k F i j).filter (l ∈ ·) = ∅ :=
        eq_empty_of_forall_notMem fun A ha => hl'
          ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ha).1).1).1 (mem_filter.mp ha).2)
      rw [degree,e',card_empty,Nat.cast_zero,mul_zero]
      positivity
    exact le_trans (mul_le_mul (le_max_right ..) (Nat.cast_le.mpr
      (card_le_card (filter_subset ..))) (Nat.cast_nonneg _) (le_max_of_le_right ht.le)) (le_max_right ..)

end Weighted
end Furedi.Small


