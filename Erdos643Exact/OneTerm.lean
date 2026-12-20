module

public import Erdos643Exact.FirstSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Two necessary inequalities for a family with given maximum intersection.
The tests use the lower endpoints for c and q and the upper endpoint for v. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {q c v z j : ℕ}

lemma avg_test (hu : F ⊆ X.powersetCard k) (hx : x ∈ X)
    (hs : SmallInter (outside F x) h) (hz : z ≤ (outside F x).card)
    (hp : 1 ≤ z) (hv : X.card-1 ≤ v) :
    z*k^2 ≤ v*(k+(z-1)*h) := by
  obtain ⟨H,hh,ch⟩ := exists_subset_card_eq hz
  have hi : SmallInter H h := fun _ _ ha hb ne => hs (hh ha) (hh hb) ne
  have e := hi.cauchy (hh.trans (outside_sub hu))
  rw [ch,card_erase_of_mem hx] at e
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [e,Nat.mul_le_mul_right (z*(k+(z-1)*h)) hv]

lemma one_term_le (hj : j < k) (hc : c ≤ n-2*k)
    (hv : n-1 ≤ v) (hz : z ≤ q) (hp : 1 ≤ z) (hn' : k+1 ≤ n) :
    (c-1).choose j * ((k.choose (j+1):ℝ) *
      ((k.choose (j+1):ℝ)/v.choose (j+1)-1/(z:ℝ))) ≤ weightedSum (n-1) k (n-2*k) q := by
  have h₀ : (0:ℝ) < (n-1).choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hz' : (0:ℝ) < z := Nat.cast_pos.mpr hp
  have g : (k.choose (j+1):ℝ)/v.choose (j+1)-1/(z:ℝ) ≤
      (k.choose (j+1):ℝ)/(n-1).choose (j+1)-1/(q:ℝ) := by
    apply sub_le_sub
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h₀
        (Nat.cast_le.mpr (Nat.choose_le_choose _ hv))
    · exact div_le_div_of_nonneg_left zero_le_one hz' (Nat.cast_le.mpr hz)
  unfold weightedSum
  apply le_trans _ (single_le_sum (f := fun i =>
    ((n-2*k-1).choose i:ℝ) * codegreeTerm (n-1) k q (i+1))
    (fun i _ => by unfold codegreeTerm; positivity) (mem_range.mpr hj))
  unfold codegreeTerm
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (g.trans (le_max_right (0:ℝ) _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.choose_le_choose j (Nat.sub_le_sub_right hc 1))) (by positivity)

def TermTest (k h c v z j : ℕ) : Prop :=
  let L := cliqueSize k h * (c-1).choose j * k.choose (j+1)
  L * k.choose (j+1) * z ≤ (2*k-1).choose k * v.choose (j+1) * z + L*v.choose (j+1)

theorem one_term (hk : 1 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h < k) (hj : j < k)
    (hc' : c ≤ X.card-2*k) (hv : X.card-1 ≤ v)
    (hz : z ≤ (outside F x).card) (hp : 1 ≤ z) :
    TermTest k h c v z j := by
  have g := (one_term_le hj hc' hv hz hp (by omega)).trans
    (weighted_bound hk hn hx hu hf (hp.trans hz) hs hh)
  have hg : 0 ≤ gamma k h := div_nonneg (J_pos hk).le (Nat.cast_nonneg _)
  have hm : (missing X k F x).card ≤ (outside F x).card := by
    rw [outside_eq hk hx hu hc]
    exact Nat.le_add_right ..
  have g' := g.trans (show gamma k h * (missing X k F x).card / (outside F x).card ≤
      gamma k h by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hp.trans hz))]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hg)
  have hd : (0:ℝ) < cliqueSize k h := Nat.cast_pos.mpr (cliqueSize_pos hh)
  have hv' : (0:ℝ) < v.choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hz' : (0:ℝ) < z := Nat.cast_pos.mpr hp
  rw [gamma,J] at g'
  field_simp at g'
  unfold TermTest
  dsimp only
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [g']

end Furedi.Small
