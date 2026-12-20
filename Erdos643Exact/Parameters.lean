module

public import Erdos643Exact.Gap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The numerical parameters and identities (4.1) in real arithmetic. -/

@[expose] public section

namespace Furedi.Spectral

def N (n k : ℕ) : ℝ := n.choose k
def S (n k : ℕ) : ℝ := (n-1).choose (k-1)
def B (n k : ℕ) : ℝ := (n-2).choose (k-1)
def D (n k : ℕ) : ℝ := (n-1-k).choose (k-1)
def G (n k : ℕ) : ℝ := D n k - ((n-k-3).choose (n-2*k) : ℝ)

variable {n k : ℕ}

lemma N_pos (hn : k ≤ n) : 0 < N n k := Nat.cast_pos.mpr (Nat.choose_pos hn)

lemma S_pos (hn : k ≤ n) : 0 < S n k :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

lemma B_pos (hn : k + 1 ≤ n) : 0 < B n k :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

lemma D_pos (hn : 2*k ≤ n) : 0 < D n k :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

lemma D_eq (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    D n k = ((n-k-1).choose (n-2*k) : ℝ) := by
  unfold D
  rw [show n-1-k = n-k-1 by omega, Nat.choose_symm_of_eq_add (a := k-1)
    (b := n-2*k) (by omega)]

lemma G_pos (hk : 3 ≤ k) (hn : 2*k+1 ≤ n) : 0 < G n k := by
  rw [G, D_eq (by omega) (by omega), sub_pos, Nat.cast_lt]
  apply lt_of_le_of_lt (Nat.choose_le_choose _ (show n-k-3 ≤ n-k-2 by omega))
  conv_rhs => rw [show n-k-1 = n-k-2+1 by omega, Nat.choose_succ_left _ _ (by omega)]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

lemma G_le_D (n k : ℕ) : G n k ≤ D n k := sub_le_self _ (Nat.cast_nonneg _)

lemma S_mul (hk : 1 ≤ k) (hn : k ≤ n) : (n : ℝ) * S n k = N n k * k := by
  have he := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel hk] at he
  unfold N S
  exact_mod_cast he

lemma B_mul (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    ((n : ℝ)-1) * B n k = ((n : ℝ)-k) * S n k := by
  have he := Nat.choose_mul_succ_eq (n-2) (k-1)
  rw [show n-2+1 = n-1 by omega, show n-1-(k-1) = n-k by omega,
    Nat.mul_comm, Nat.mul_comm _ (n-k)] at he
  unfold B S
  rw [← Nat.cast_sub (show k ≤ n by omega), ← Nat.cast_one (R := ℝ),
    ← Nat.cast_sub (show 1 ≤ n by omega)]
  exact_mod_cast he

lemma S_sub_B (hk : 2 ≤ k) (hn : k ≤ n) :
    S n k - B n k = ((n-2).choose (k-2) : ℝ) := by
  unfold S B
  conv_lhs => lhs; rw [show n-1 = n-2+1 by omega, Nat.choose_succ_left _ _ (by omega)]
  rw [show k-1-1 = k-2 by omega, Nat.cast_add, add_sub_cancel_right]

lemma disj_mul (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (((n-k).choose k : ℝ) + D n k) * S n k = N n k * D n k := by
  have he := Nat.add_one_mul_choose_eq (n-k-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n-k by omega), Nat.sub_add_cancel hk,
    show n-k-1 = n-1-k by omega] at he
  have h : ((n : ℝ) - k) * D n k = ((n-k).choose k : ℝ) * k := by
    unfold D
    rw [← Nat.cast_sub (show k ≤ n by omega)]
    exact_mod_cast he
  apply mul_right_cancel₀ (show (k : ℝ) ≠ 0 by exact_mod_cast (show k ≠ 0 by omega))
  calc
    _ = (((n-k).choose k : ℝ) * k + D n k * k) * S n k := by ring
    _ = (n : ℝ) * S n k * D n k := by rw [← h]; ring
    _ = _ := by rw [S_mul hk (by omega)]; ring

end Furedi.Spectral
