module

public import Erdos643Exact.Projection

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lemma 7 and its consequences (4.2)–(4.3). -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {n k : ℕ}

lemma constant_split (hn : k ≤ X.card) (hu : F ⊆ X.powersetCard k) :
    (F.card : ℝ) = dot (X.powersetCard k) (centered X k F) (centered X k F) +
      (F.card : ℝ)^2 / N X.card k ∧
    dot (X.powersetCard k) (adj (X.powersetCard k) (ind F)) (ind F) =
      dot (X.powersetCard k) (adj (X.powersetCard k) (centered X k F)) (centered X k F) +
      ((X.card-k).choose k : ℝ) * ((F.card : ℝ)^2 / N X.card k) := by
  have hd : (fun A => ind F A - centered X k F A) = fun _ => avg X k F := by
    funext A
    simp [centered]
  have hc : dot (X.powersetCard k) (fun _ => avg X k F) (fun _ => avg X k F) =
      (F.card : ℝ)^2 / N X.card k := by
    rw [dot, sum_const, nsmul_eq_mul, card_powersetCard]
    change N X.card k * (avg X k F * avg X k F) = _
    unfold avg
    have := (N_pos hn).ne'
    field_simp
  rw [← hc, ← dot_ind hu, ← hd]
  apply split_energy
  · intro A ha
    rw [hd, adj_const ha]
    simp [centered]
  · rw [hd, dot, ← mul_sum, centered_sum hn hu, mul_zero]

lemma projection_split (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k) :
    dot (X.powersetCard k) (centered X k F) (centered X k F) =
      delta X k F + B X.card k * (∑ i ∈ X, (coeff X k F i)^2) ∧
    dot (X.powersetCard k) (adj (X.powersetCard k) (centered X k F)) (centered X k F) =
      dot (X.powersetCard k) (adj (X.powersetCard k) (residual X k F)) (residual X k F) +
      -D X.card k * (B X.card k * (∑ i ∈ X, (coeff X k F i)^2)) := by
  have hb := coeff_sum (by omega) hu
  have hd : (fun A => centered X k F A - residual X k F A) = pointSum (coeff X k F) := by
    funext A
    simp [residual]
  rw [delta, ← dot_pointSum_self hk (by omega) hb, ← hd]
  apply split_energy
  · intro A ha
    rw [hd, adj_pointSum (by omega) ha hb, ← hd]
  · rw [hd]
    exact Vanish_ortho (residual_vanish hk hn hu) _

lemma coeff_norm (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k) :
    B X.card k * (∑ i ∈ X, (coeff X k F i)^2) =
      F.card - (F.card : ℝ)^2 / N X.card k - delta X k F := by
  linarith only [(constant_split (by omega) hu).1, (projection_split hk hn hu).1]

/-- Second assertion of Lemma 7. -/
theorem variance (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k) :
    (∑ i ∈ X, (offset X k F i)^2) =
      B X.card k * (F.card - (F.card : ℝ)^2 / N X.card k - delta X k F) := by
  rw [← coeff_norm hk hn hu, mul_sum, mul_sum]
  have := (B_pos hn).ne'
  exact sum_congr rfl fun i _ => by unfold coeff; field_simp

private lemma main_term (hk : 1 ≤ k) (hn : 2*k ≤ n) (s : ℝ) :
    (((n-k).choose k : ℝ) + D n k) * (s^2 / N n k) - D n k * s =
      D n k * s * (s - S n k) / S n k := by
  have hs := (S_pos (show k ≤ n by omega)).ne'
  have hn' := (N_pos (show k ≤ n by omega)).ne'
  field_simp
  linarith only [congrArg (fun x : ℝ => x * s^2) (disj_mul hk hn)]

/-- First assertion of Lemma 7, counting both orders of each disjoint pair. -/
theorem spectral_lower (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k) :
    D X.card k * F.card * (F.card - S X.card k) / S X.card k + G X.card k * delta X k F ≤
      ((∑ A ∈ F, (F.filter (Disjoint A)).card : ℕ) : ℝ) := by
  have hn' : k+1 ≤ X.card := by omega
  have hg := (residual_vanish hk hn' hu).energy hn (by omega) le_rfl
  rw [← disjoint_energy hu, (constant_split (by omega) hu).2, (projection_split hk hn' hu).2,
    coeff_norm hk hn' hu, ← main_term (by omega) (by omega), G, delta]
  linarith only [hg]

def M (n k : ℕ) : ℝ := bound n k
def Lambda (n k : ℕ) : ℝ := M n k - M n k ^ 2 / N n k
def E (n k : ℕ) : ℝ :=
  (2 * (n.choose (2*k) : ℝ) - D n k * M n k * (((n-1)/k : ℕ) : ℝ) / S n k) / G n k

lemma M_eq (n k : ℕ) : M n k = S n k + (((n-1)/k : ℕ) : ℝ) := by
  rw [M, bound, Nat.cast_add, S]

/-- Equation (4.2). -/
theorem delta_le_E (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) : delta X k F ≤ E X.card k := by
  have h := (spectral_lower (by omega) hn hu).trans (Nat.cast_le.mpr (disjoint_count hu hf))
  have hm : (F.card : ℝ) = M X.card k := by rw [hc, M]
  rw [hm, show M X.card k - S X.card k = (((X.card-1)/k : ℕ) : ℝ) by
    rw [M_eq, add_sub_cancel_left], Nat.cast_mul, Nat.cast_ofNat] at h
  rw [E, le_div_iff₀ (G_pos hk hn)]
  linarith only [h]

/-- Equation (4.3). -/
lemma coeff_norm_M (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hc : F.card = bound X.card k) :
    B X.card k * (∑ i ∈ X, (coeff X k F i)^2) = Lambda X.card k - delta X k F := by
  rw [coeff_norm hk hn hu, hc, Lambda, M]

end Furedi.Spectral
