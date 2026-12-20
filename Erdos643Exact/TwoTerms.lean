module

public import Erdos643Exact.SmallInterval

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combine two distinct terms of the weighted estimate. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {c v z q i j r s : ℕ}

def exceeds (k h c v z j r : ℕ) : Bool :=
  let L := 100 * fastChoose (2*k-2-h) (k-1-h) * fastChoose (c-1) j * fastChoose k (j+1)
  decide (r * fastChoose (2*k-1) k * fastChoose v (j+1) * z + L*fastChoose v (j+1) <
    L * fastChoose k (j+1) * z)

lemma exceeds_sound (hj : j < k) (hh : h < k) (hc : c ≤ n-2*k)
    (hv : n-1 ≤ v) (hz : z ≤ q) (hp : 1 ≤ z) (hn' : k+1 ≤ n)
    (ht : exceeds k h c v z j r = true) :
    (r:ℝ) * gamma k h < 100 * (((n-2*k-1).choose j:ℝ) * codegreeTerm (n-1) k q (j+1)) := by
  have h₀ : (0:ℝ) < (n-1).choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hz' : (0:ℝ) < z := Nat.cast_pos.mpr hp
  have g : (k.choose (j+1):ℝ)/v.choose (j+1)-1/(z:ℝ) ≤
      (k.choose (j+1):ℝ)/(n-1).choose (j+1)-1/(q:ℝ) := by
    apply sub_le_sub
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h₀
        (Nat.cast_le.mpr (Nat.choose_le_choose _ hv))
    · exact div_le_div_of_nonneg_left zero_le_one hz' (Nat.cast_le.mpr hz)
  have h₁ : (r:ℝ)*gamma k h < 100 * (((c-1).choose j:ℝ) *
      ((k.choose (j+1):ℝ) * ((k.choose (j+1):ℝ)/v.choose (j+1)-1/(z:ℝ)))) := by
    have hd : (0:ℝ) < cliqueSize k h := Nat.cast_pos.mpr (cliqueSize_pos hh)
    have hv' : (0:ℝ) < v.choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [gamma,J]
    field_simp
    simp only [exceeds,fastChoose_eq,decide_eq_true_eq] at ht
    have ht' := Nat.cast_lt (α := ℝ) |>.mpr ht
    push_cast at ht'
    unfold cliqueSize
    linarith only [ht']
  apply lt_of_lt_of_le h₁
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold codegreeTerm
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (g.trans (le_max_right (0:ℝ) _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.choose_le_choose j (Nat.sub_le_sub_right hc 1))) (by positivity)

theorem two_terms (hk : 1 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h < k) (hi : i < k) (hj : j < k)
    (hne : i ≠ j) (he : r+s=100)
    (hc' : c ≤ X.card-2*k) (hv : X.card-1 ≤ v)
    (hz : z ≤ (outside F x).card) (hp : 1 ≤ z)
    (h₁ : exceeds k h c v z i r = true) (h₂ : exceeds k h c v z j s = true) : False := by
  let f := fun l => ((X.card-2*k-1).choose l:ℝ) *
    codegreeTerm (X.card-1) k (outside F x).card (l+1)
  have hsub : ({i,j} : Finset ℕ) ⊆ range k := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    exact mem_range.mpr (by omega)
  have g : ∑ l ∈ ({i,j} : Finset ℕ), f l ≤ weightedSum (X.card-1) k
      (X.card-2*k) (outside F x).card :=
    sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => by unfold f codegreeTerm; positivity)
  rw [sum_pair hne] at g
  have h₃ : (r:ℝ)*gamma k h < 100*f i := exceeds_sound hi hh hc' hv hz hp (by omega) h₁
  have h₄ : (s:ℝ)*gamma k h < 100*f j := exceeds_sound hj hh hc' hv hz hp (by omega) h₂
  have e := add_lt_add h₃ h₄
  rw [← add_mul,← Nat.cast_add,he,Nat.cast_ofNat] at e
  have h₅ := g.trans (weighted_bound hk hn hx hu hf (hp.trans hz) hs hh)
  have hg : 0 ≤ gamma k h := div_nonneg (J_pos hk).le (Nat.cast_nonneg _)
  have hm : (missing X k F x).card ≤ (outside F x).card := by
    rw [outside_eq hk hx hu hc]
    exact Nat.le_add_right ..
  have g' := h₅.trans (show gamma k h * (missing X k F x).card / (outside F x).card ≤
      gamma k h by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hp.trans hz))]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hg)
  linarith only [e,g']

end Furedi.Small
