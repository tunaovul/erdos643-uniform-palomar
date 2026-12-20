module

public import Erdos643Exact.InductiveCentre

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The disjoint-union parameters above 3k and equations (6.2)–(6.3). -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k n : ℕ} {x : V}

def J (k : ℕ) : ℝ := (2*k-1).choose k
def K (n k : ℕ) : ℝ := (n-1).choose k
def P (n k : ℕ) : ℝ := K n k / J k
def R (n k : ℕ) : ℝ := (2 * (n.choose (2*k) : ℝ) / G n k + (n-1 : ℝ)) / D n k

lemma J_pos (hk : 1 ≤ k) : 0 < J k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))

lemma K_pos (hn : k+1 ≤ n) : 0 < K n k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))

lemma P_pos (hk : 1 ≤ k) (hn : k+1 ≤ n) : 0 < P n k := div_pos (K_pos hn) (J_pos hk)

lemma J_twice (hk : 1 ≤ k) : 2 * J k = N (2*k) k := by
  have e := S_mul hk (show k ≤ 2*k by omega)
  have hs : S (2*k) k = J k := by
    rw [S, J, Nat.choose_symm_of_eq_add (a := k-1) (b := k) (by omega)]
  rw [hs, Nat.cast_mul, Nat.cast_ofNat] at e
  apply mul_right_cancel₀ (show (k : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  linarith

lemma K_mul (hk : 1 ≤ k) (hn : k ≤ n) :
    K n k * k = ((n : ℝ)-k) * S n k := by
  have h := Nat.choose_succ_right_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel hk, show n-1-(k-1) = n-k by omega] at h
  rw [K, S, mul_comm ((n : ℝ)-k), ← Nat.cast_sub hn]
  exact_mod_cast h

lemma D_ge_J (hk : 1 ≤ k) (hn : 3*k ≤ n) : J k ≤ D n k := by
  rw [J, D, Nat.choose_symm_of_eq_add (n := 2*k-1) (a := k) (b := k-1) (by omega)]
  exact Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))

lemma P_mul (hk : 1 ≤ k) (n : ℕ) :
    P n k * D n k = ((n-1).choose (2*k-1) : ℝ) := by
  rw [P, div_mul_eq_mul_div, div_eq_iff (J_pos hk).ne', K, D, J, ← Nat.cast_mul,
    ← Nat.cast_mul, unions_identity]

lemma P_formula (hk : 1 ≤ k) (hn : k ≤ n) :
    P n k * (k * J k) = ((n : ℝ)-k) * S n k := by
  rw [← K_mul hk hn, P]
  have := J_pos hk
  field_simp

lemma unions_formula (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    2 * (n.choose (2*k) : ℝ) * k = n * (P n k * D n k) := by
  have h := S_mul (show 1 ≤ 2*k by omega) hn
  rw [S, N, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [P_mul hk]
  linarith only [h]

lemma R_formula (hk : 3 ≤ k) (hn : 2*k+1 ≤ n) :
    R n k = ((n : ℝ)-1) / D n k + n * ((n : ℝ)-k) * S n k / ((k : ℝ)^2 * J k * G n k) := by
  have hd := D_pos (show 2*k ≤ n by omega)
  have hj := J_pos (show 1 ≤ k by omega)
  have hg := G_pos hk hn
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [R, add_div, add_comm]
  congr 1
  field_simp
  linarith only [congrArg (fun t : ℝ => t * (k * J k)) (unions_formula
    (show 1 ≤ k by omega) (show 2*k ≤ n by omega)), congrArg (fun t : ℝ => t * n * D n k)
      (P_formula (show 1 ≤ k by omega) (show k ≤ n by omega))]

lemma max_outside_R (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X) (hmax : MaxDegree F X x) :
    ((outside F x).card : ℝ) ≤ R X.card k * D X.card k := by
  rw [R, div_mul_cancel₀ _ (D_pos (by omega)).ne']
  exact max_outside hk hn hi hu hf hc hx hmax

/-- Equation (6.2). -/
theorem max_outside_P (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X) (hmax : MaxDegree F X x)
    (hr : R X.card k < 1) :
    ((outside F x).card : ℝ) ≤ P X.card k / (1 - R X.card k) := by
  let m := (missing X k F x).card
  let q := (outside F x).card
  have hq := max_outside_R hk hn hi hu hf hc hx hmax
  have hm : (m : ℝ) ≤ R X.card k * D X.card k := by
    apply le_trans _ hq
    apply Nat.cast_le.mpr
    rw [outside_eq (by omega) hx hu hc]
    exact Nat.le_add_right _ _
  have hd := D_pos (show 2*k ≤ X.card by omega)
  have hmd : m ≤ (X.card-1-k).choose (k-1) :=
    Nat.cast_le (α := ℝ) |>.mp (hm.trans (by
      change _ ≤ D X.card k
      exact mul_le_of_le_one_left hd.le hr.le))
  have h := Nat.cast_le (α := ℝ) |>.mpr (unions_through (by omega) hx hu hf)
  rw [Nat.cast_mul, Nat.cast_sub hmd, ← P_mul (by omega)] at h
  change (q : ℝ) * (D X.card k - m) ≤ P X.card k * D X.card k at h
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  apply le_of_mul_le_mul_right _ hd
  linarith only [h,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) q)]

end Furedi.Spectral
