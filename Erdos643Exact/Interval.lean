module

public import Erdos643Exact.MiddleLarge

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Part B. Two integer inequalities suffice for an entire interval in n. -/

@[expose] public section

namespace Furedi.Spectral
variable {k n a b h u : ℕ}

def fastChoose (n k : ℕ) := n.descFactorial k / k.factorial

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def Row (k a b u : ℕ) : Prop :=
  u < k ∧ 3*k ≤ a ∧
  2*prefixFactor k*((b-k)*fastChoose (a-1) (k-1)) ≤
    fastChoose (k-1+u) u * (k*fastChoose (a-1-k) (k-1)) ∧
  10*((b-k)*fastChoose (a-1) (k-1))*fastChoose (b-1-k) u <
    9*fastChoose (2*k-1) k * fastChoose (k-1) u * (k*fastChoose (a-1-k) (k-1))

lemma interval_theta (hk : 1 ≤ k) (ha : 3*k ≤ a) (hl : a ≤ n) (hr : n ≤ b) :
    Theta n k * (k * D a k) ≤ ((b-k:ℕ):ℝ)*S a k := by
  have h : S n k / D n k ≤ S a k / D a k := by
    clear hr
    induction n,hl using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (S_D_anti hk (by omega)).trans ih
  have hd := D_pos (show 2*k ≤ a by omega)
  rw [div_le_div_iff₀ (D_pos (by omega)) hd] at h
  have hh : (n:ℝ)-k ≤ ((b-k:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ b)]
    gcongr
  apply le_of_mul_le_mul_right _ (D_pos (by omega : 2*k ≤ n))
  have e : Theta n k * D n k * k = ((n:ℝ)-k)*S n k := by
    rw [Theta_mul (by omega),K_mul hk (by omega)]
  linarith only [congrArg (fun t : ℝ => t*D a k) e,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (b-k)),
    mul_le_mul_of_nonneg_right hh (mul_nonneg (S_pos (by omega : k ≤ n)).le hd.le)]

lemma interval_weight (hk : 1 ≤ k) (hn : 3*k ≤ n) (hr : n ≤ b) (hu : u < k)
    (hd : k-h ≤ u) (hw : 9*(weight (n-2*k) h:ℝ) ≤ 10*P n k) :
    9 * J k * (k-1).choose u ≤ 10*Theta n k * (b-1-k).choose u := by
  have e : D n k * (k-1).choose u =
      ((n-1-k).choose u : ℝ)*weight (n-2*k) (k-u) := by
    rw [D,← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul (show u ≤ k-1 by omega),weight,
      show n-1-k-u=n-2*k+(k-u)-1 by omega,show k-1-u=k-u-1 by omega,
      Nat.choose_symm_of_eq_add (n := n-2*k+(k-u)-1) (a := k-u-1) (b := n-2*k) (by omega)]
  have h' := weight_mono (n-2*k) (show k-u ≤ h by omega)
  have g : 9*(weight (n-2*k) (k-u):ℝ) ≤ 10*P n k :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') (by norm_num)) hw
  rw [P,← mul_div_assoc,le_div_iff₀ (J_pos hk),← Theta_mul (by omega)] at g
  apply le_of_mul_le_mul_right _ (D_pos (by omega : 2*k ≤ n))
  have c := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose u
    (show n-1-k ≤ b-1-k by omega))
  have ht := Theta_pos hk (show 2*k ≤ n by omega)
  have hD := D_pos (show 2*k ≤ n by omega)
  linarith only [congrArg (fun t : ℝ => 9*J k*t) e,
    mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) ((n-1-k).choose u)),
    mul_le_mul_of_nonneg_left c (mul_pos ht hD).le]

theorem Row.sound (r : Row k a b u) (hl : a ≤ n) (hr : n ≤ b) : MiddleTest n k := by
  unfold Row at r
  simp only [fastChoose_eq] at r
  obtain ⟨hu,ha,cl,wt⟩ := r
  have hk : 1 ≤ k := by omega
  have hp := interval_theta hk ha hl hr
  have hd : 0 < (k:ℝ)*D a k := mul_pos (Nat.cast_pos.mpr hk) (D_pos (by omega))
  intro h _ hh hw hc
  rcases le_or_gt (k-h) u with he|he
  · have hw' := interval_weight hk (by omega) hr hu he hw
    have g : 10*(((b-k:ℕ):ℝ)*S a k)*(b-1-k).choose u <
        9*J k*(k-1).choose u*(k*D a k) := by
      unfold S J D
      exact_mod_cast wt
    linarith only [g,mul_le_mul_of_nonneg_right hw' hd.le,
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) ((b-1-k).choose u))]
  · have g : 2*(prefixFactor k:ℝ)*(((b-k:ℕ):ℝ)*S a k) ≤
        (k-1+u).choose u*(k*D a k) := by
      unfold S D
      exact_mod_cast cl
    linarith only [g,mul_lt_mul_of_pos_right hc hd,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (clique_choose hh he)) hd.le,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) (prefixFactor k))]

end Furedi.Spectral
