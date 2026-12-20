module

public import Erdos643Exact.PrefixSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The ratio test for the tail of the T_s sum and inequality (7.2). -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral

variable {n k c v q h j : ℕ}

private lemma next_choose {a i : ℕ} (h : i ≤ a) :
    (a.choose (i+1) : ℝ) = a.choose i * ((a : ℝ)-i) / (i+1) := by
  have e := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq a i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at e
  exact (eq_div_iff (by positivity : (i : ℝ)+1 ≠ 0)).mpr e

lemma term_step (hc : k ≤ c) (hv : c ≤ v) (hj : j+1 < k) :
    term v k c (j+1) * (((j : ℝ)+1)*(j+2)) ≤
      term v k c j * ((k : ℝ)-(j+1))^2 := by
  have h₁ : (j : ℝ)+1 < v := by exact_mod_cast (show j+1 < v by omega)
  have h₂ : (c : ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0 : ℝ) < v.choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hp' : 0 < (v : ℝ)-(j+1) := by linarith
  have he : term v k c (j+1) * (((j : ℝ)+1)*(j+2)) * ((v : ℝ)-(j+1)) =
      term v k c j * ((k : ℝ)-(j+1))^2 * ((c : ℝ)-(j+1)) := by
    rw [term, term, next_choose (show j ≤ c-1 by omega), next_choose (show j+1 ≤ k by omega),
      next_choose (show j+1 ≤ v by omega), Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ c by omega), Nat.cast_one]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hp'
  rw [he]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (mul_nonneg (term_nonneg ..) (sq_nonneg _))

lemma term_tail (hk : 32 ≤ k) (hc : k ≤ c) (hv : c ≤ v)
    (hj : (k-1)/2 ≤ j) (hj' : j < k) :
    term v k c j ≤ 3/2 * term v k c ((k-1)/2-1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    let a := (k-1)/2-1
    have he : (k-1)/2 = a+1 := by unfold a; omega
    have h₁ : (15:ℝ) ≤ a+1 := by exact_mod_cast (show 15 ≤ a+1 by omega)
    have h₂ : (k : ℝ) ≤ 2*(a+1)+2 := by exact_mod_cast (show k ≤ 2*(a+1)+2 by omega)
    have h₃ : (a : ℝ)+1 ≤ k := by exact_mod_cast (show a+1 ≤ k by omega)
    have hs : ((k : ℝ)-(a+1))^2 ≤ 3/2 * (((a : ℝ)+1)*(a+2)) := by
      have hl := pow_le_pow_left₀ (sub_nonneg.mpr h₃)
        (show (k : ℝ)-(a+1) ≤ a+1+2 by linarith) 2
      nlinarith
    change term v k c ((k-1)/2) ≤ 3/2 * term v k c a
    rw [he]
    apply le_of_mul_le_mul_right _ (show 0 < ((a : ℝ)+1)*(a+2) by positivity)
    linarith only [term_step hc hv (show a+1 < k by omega),
      mul_le_mul_of_nonneg_left hs (term_nonneg v k c a)]
  | succ j hj ih =>
    apply le_trans _ (ih (by omega))
    have h₁ : (k : ℝ) ≤ 2*((j : ℝ)+1) := by exact_mod_cast (show k ≤ 2*(j+1) by omega)
    have h₂ : (j : ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
    have hs : ((k : ℝ)-(j+1))^2 ≤ ((j : ℝ)+1)*(j+2) := by
      have hl := pow_le_pow_left₀ (sub_nonneg.mpr h₂)
        (show (k : ℝ)-(j+1) ≤ j+1 by linarith) 2
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    apply le_of_mul_le_mul_right _ (show 0 < ((j : ℝ)+1)*(j+2) by positivity)
    exact (term_step hc hv hj').trans (mul_le_mul_of_nonneg_left hs (term_nonneg ..))

def prefixFactor (k : ℕ) := k - (k-1)/2 + 1

lemma prefixFactor_pos (k : ℕ) : 0 < (prefixFactor k : ℝ) := by
  unfold prefixFactor
  positivity

lemma prefix_fraction (hk : 32 ≤ k) (hc : k ≤ c) (hv : c ≤ v) :
    (∑ j ∈ range k, term v k c j) ≤
      (prefixFactor k : ℝ) * (∑ j ∈ range ((k-1)/2), term v k c j) := by
  let u := (k-1)/2
  let a := ∑ j ∈ range u, term v k c j
  have hs : range u ⊆ range k := range_mono (by unfold u; omega)
  have ha : 3/2 * term v k c (u-1) ≤ a := by
    let j := u-2
    have hj : 14 ≤ j+1 := by unfold j u; omega
    have hj' : j+1 = u-1 := by unfold j u; omega
    have e : term v k c (j+1) ≤ 2 * term v k c j := by
      have h₀ : (14:ℝ) ≤ j+1 := by exact_mod_cast hj
      have h₁ : (k:ℝ) ≤ 2*(j+1)+4 := by
        exact_mod_cast (show k ≤ 2*(j+1)+4 by unfold u at *; omega)
      have h₂ : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by unfold u at *; omega)
      have h₃ : ((k:ℝ)-(j+1))^2 ≤ 2*((j+1:ℝ)*(j+2)) := by
        have h := pow_le_pow_left₀ (sub_nonneg.mpr h₂)
          (show (k:ℝ)-(j+1) ≤ j+1+4 by linarith) 2
        nlinarith
      apply le_of_mul_le_mul_right _ (show 0 < ((j : ℝ)+1)*(j+2) by positivity)
      linarith only [term_step hc hv (show j+1 < k by unfold u at *; omega),
        mul_le_mul_of_nonneg_left h₃ (term_nonneg v k c j)]
    unfold a
    rw [show u = j+1+1 by unfold j u; omega, Nat.add_sub_cancel,
      sum_range_succ,sum_range_succ]
    linarith only [e,show 0 ≤ ∑ i ∈ range j, term v k c i from
      sum_nonneg fun _ _ => term_nonneg ..]
  have h : (∑ j ∈ range k \ range u, term v k c j) ≤
      ∑ _j ∈ range k \ range u, a := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    have hi := le_of_not_gt (fun h => hj' (mem_range.mpr h))
    exact (term_tail hk hc hv hi (mem_range.mp hj)).trans
      ha
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs, card_range, card_range] at h
  rw [← sum_sdiff hs]
  change _ + a ≤ ((k-u+1 : ℕ) : ℝ) * a
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add h le_rfl

def Theta (n k : ℕ) := K n k / D n k

lemma Theta_pos (hk : 1 ≤ k) (hn : 2*k ≤ n) : 0 < Theta n k :=
  div_pos (K_pos (by omega)) (D_pos hn)

lemma weighted_scaled (hk : 32 ≤ k) (hn : 3*k+2 ≤ n) (hh : k ≤ 2*h)
    (hq : weight (n-2*k) h ≤ q) (hp : 0 < q) :
    J k ≤ 2 * (prefixFactor k : ℝ) * Theta n k * weightedSum (n-1) k (n-2*k) q := by
  have hc : k ≤ n-2*k := by omega
  have hv : n-1+1 = 2*k+(n-2*k) := by omega
  have hf := prefixFactor_pos k
  have h₁ := prefix_lower hk hc hv hh hq hp
  have h₂ := prefix_fraction hk hc (show n-2*k ≤ n-1 by omega)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have he := sum_term (show 1 ≤ k by omega) (show 2*k+1 ≤ n by omega)
  have hd := D_pos (show 2*k ≤ n by omega)
  have ha := mul_le_mul_of_nonneg_left h₃ (K_pos (show k+1 ≤ n by omega)).le
  unfold Theta
  field_simp
  linarith only [he,ha]

/-- Equation (7.2), for the whole range k ≥ 32. -/
theorem clique_upper {V : Type*} [DecidableEq V] {X : Finset V}
    {F : Finset (Finset V)} {x : V} (hk : 32 ≤ k) (hn : 3*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : SmallInter (outside F x) h) (hh : h < k) (hl : k ≤ 2*h)
    (hw : weight (X.card-2*k) h ≤ (missing X k F x).card) :
    (cliqueSize k h : ℝ) < 2 * (prefixFactor k : ℝ) * Theta X.card k := by
  have hq := outside_eq (by omega) hx hu hc
  have hp : (missing X k F x).card < (outside F x).card := by
    rw [hq]
    exact Nat.lt_add_of_pos_right (Nat.div_pos (by omega) (by omega))
  have hp' : 0 < (outside F x).card := Nat.zero_lt_of_lt hp
  have hpf := prefixFactor_pos k
  have h₁ := weighted_scaled hk hn hl (hw.trans hp.le) hp'
  have h₂ := weighted_bound (by omega) (by omega) hx hu hf hp' hi hh
  have ht := Theta_pos (show 1 ≤ k by omega) (show 2*k ≤ X.card by omega)
  have hj := J_pos (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < cliqueSize k h := Nat.cast_pos.mpr (cliqueSize_pos hh)
  have hg : 0 < gamma k h := div_pos hj hs
  have hw' : weightedSum (X.card-1) k (X.card-2*k) (outside F x).card < gamma k h := by
    apply h₂.trans_lt
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hp')]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hp) hg
  have e := h₁.trans_lt (mul_lt_mul_of_pos_left hw'
    (show 0 < 2 * (prefixFactor k : ℝ) * Theta X.card k by positivity))
  unfold gamma at e
  field_simp at e
  linarith only [e]

end Furedi.Spectral
