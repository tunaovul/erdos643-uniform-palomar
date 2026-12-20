module

public import Erdos643Exact.EightTangent

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The denominators and entry count at rank eight. -/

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

lemma entries_fine {a b : ℕ} (hk : 4 ≤ k) (hn : k ≤ X.card)
    (h0 : 1000*a ≤ b*b) (h1 : b*X.card ≤ 1000*(X.card-(k-1))) (hu : F ⊆ X.powersetCard k)
    (hc : F.card = bound X.card k) (he : (X.card:ℝ)*s = X.card.choose (k-2)) :
    ((a:ℝ)/1000) * (X.card:ℝ)^2 * k * s ≤
      ∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card : ℝ) := by
  have h₁ := Nat.choose_succ_right_eq X.card (k-1)
  have h₂ := Nat.choose_succ_right_eq X.card (k-2)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h₁
  rw [show k-2+1=k-1 by omega] at h₂
  have h₃ : X.card * (X.card-1).choose (k-1) = X.card.choose k * k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ X.card by omega),
      Nat.sub_add_cancel (show 1 ≤ k by omega)] using Nat.add_one_mul_choose_eq (X.card-1) (k-1)
  have h : X.card * ((X.card-1).choose (k-1)*k*(k-1)) =
      X.card.choose (k-2) * (X.card-(k-2)) * (X.card-(k-1)) * k := by
    rw [← mul_assoc,← mul_assoc,h₃]
    rw [h₁,← h₂]; ring
  have h2 : b*X.card ≤ 1000*(X.card-(k-2)) :=
    h1.trans (Nat.mul_le_mul_left _ (by omega))
  have d : a*X.card^2 * X.card.choose (k-2) * k ≤ 1000*X.card*(F.card*k*(k-1)) := by
    have g : (X.card-1).choose (k-1) ≤ F.card := by rw [hc,bound]; exact Nat.le_add_right ..
    have i := Nat.mul_le_mul_right (X.card.choose (k-2)*k) (Nat.mul_le_mul h2 h1)
    have l := Nat.mul_le_mul_left X.card (Nat.mul_le_mul_right (k-1) (Nat.mul_le_mul_right k g))
    linarith only [i,l,h,Nat.mul_le_mul_right (X.card^2*X.card.choose (k-2)*k) h0]
  have m : (a:ℝ)*(X.card:ℝ)^2 * (X.card.choose (k-2) : ℝ)*k ≤
      1000*(X.card:ℝ)*((F.card:ℝ)*k*((k-1:ℕ):ℝ)) := by exact_mod_cast d
  rw [← he] at m
  simp_rw [← Nat.cast_sum]
  rw [total_col hu,Nat.cast_mul,Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X.card by exact_mod_cast (show 0 < X.card by omega))
  linarith only [m]


def extra8 (n : ℕ) (F : Finset (Finset V)) (s : ℝ) (w y : V) :=
  9*s*(surplus n 8 F w + surplus n 8 F y)

def weight8 (X : Finset V) (F : Finset (Finset V)) (s : ℝ) (w y : V) :=
  rootDen (4.9*s+1.6*extra8 X.card F s w y) (pairs (col X 8 F w y)).card

lemma extra_nonneg (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 17 ≤ Z.card → Z.card < X.card → Upper Z 8) (hs : 0 < s) (hw : w ∈ X) (hy : y ∈ X) :
    0 ≤ extra8 X.card F s w y := by
  have h {x : V} (hx : x ∈ X) := surplus_nonneg (by decide : 5 ≤ 8) (by omega) (erasure_upper (by omega) hi)
    hu hf hc hx
  exact mul_nonneg (by positivity) (add_nonneg (h hw) (h hy))

def den8 (X : Finset V) (F : Finset (Finset V)) (s : ℝ) (w y : V) :=
  if w ∈ X ∧ y ∈ X then weight8 X F s w y else
    max (4.9*s) (1.6*(col X 8 F w y).card)

lemma valid8 (hn : 601 ≤ X.card)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 17 ≤ Z.card → Z.card < X.card → Upper Z 8)
    (hl : ∀ j ∈ X, degree F j ≤ cutoff8 X.card*S X.card 8)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (8-2)) :
    Valid X 8 F (den8 X F s) (4.9*s) 1.6 := by
  have g (w y : V) (h : w ∈ X ∧ y ∈ X) : 4.9*s ≤ weight8 X F s w y :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (extra_nonneg hn hu hf hc hi hs h.1 h.2))) (le_max_right ..)
  refine ⟨?_,by positivity,by norm_num,?_,?_,?_⟩
  · intro i j
    simp only [den8,weight8,extra8,col_comm X 8 F i j,and_comm (a := i ∈ X),
      add_comm (surplus X.card 8 F i)]
  · intro i j
    unfold den8
    split
    · exact g _ _ ‹_›
    exact le_max_left ..
  · intro i j
    unfold den8
    split
    · exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left ..) _)
    have h := card_le_card (show pairs (col X 8 F i j) ⊆ col X 8 F i j ×ˢ col X 8 F i j from
      filter_subset ..)
    rw [card_product,← sq] at h
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_pow] at h'
    apply h'.trans (pow_le_pow_left₀ (by positivity) _ _)
    exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) (col X 8 F i j).card]) (le_max_right ..)
  · intro i j l
    unfold den8
    split
    · rename_i h
      apply le_trans _ (le_max_right ..)
      have e := extra_nonneg hn hu hf hc hi hs h.1 h.2
      by_cases hl' : l ∈ X
      · have cap := column_cap8 hn hu hf hc hi hl hs he h.1 h.2 hl'
        unfold extra8
        linarith only [cap,hs]
      have e' : (col X 8 F i j).filter (l ∈ ·) = ∅ :=
        eq_empty_of_forall_notMem fun A ha => hl'
          ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ha).1).1).1 (mem_filter.mp ha).2)
      rw [degree,e',card_empty,Nat.cast_zero,mul_zero]
      positivity
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (filter_subset ..))) (by norm_num)) (le_max_right ..)

end Weighted
end Furedi.Small
