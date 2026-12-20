module

public import Erdos643Exact.GroupTable

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Interval bounds for the spectral error and the missing count. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {a b u : ℕ}

lemma error_bound (hk : 3 ≤ k) (hn : 3*k ≤ n) :
    R n k * D n k * (k * J k) ≤ ((n:ℝ)-1)*(k * J k) + 2*n*K n k := by
  have hd := D_pos (show 2*k ≤ n by omega)
  have hg := G_pos hk (show 2*k+1 ≤ n by omega)
  have hj := J_pos (show 1 ≤ k by omega)
  have hp := P_pos (show 1 ≤ k by omega) (show k+1 ≤ n by omega)
  have h : 2*(n.choose (2*k):ℝ) / G n k * k ≤ 2*n*P n k := by
    rw [div_mul_eq_mul_div,unions_formula (by omega) (by omega),div_le_iff₀ hg]
    linarith only [mul_le_mul_of_nonneg_left (middle_G hk hn)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le)]
  have e : P n k * J k = K n k := div_mul_cancel₀ _ hj.ne'
  rw [R,div_mul_cancel₀ _ hd.ne']
  linarith only [mul_le_mul_of_nonneg_right h hj.le,congrArg (fun x : ℝ => n*x) e]

def rCheck (k a b : ℕ) :=
  let j := fastChoose (2*k-1) k
  decide (10*((b-1)*k^2*j+2*b*((b-k)*fastChoose (a-1) (k-1))) ≤
    k^2*j*fastChoose (a-1-k) (k-1))

lemma r_bound (hk : 3 ≤ k) (ha : 3*k ≤ a) (hl : a ≤ n) (hr : n ≤ b)
    (test : rCheck k a b = true) : R n k ≤ 1/10 := by
  simp only [rCheck,fastChoose_eq,decide_eq_true_eq] at test
  have tt : 10*(((b-1:ℕ):ℝ)*k^2*J k+2*b*(((b-k:ℕ):ℝ)*S a k)) ≤
      (k:ℝ)^2*J k*D a k := by
    unfold S D J
    exact_mod_cast test
  have hi := interval_theta (by omega) ha hl hr
  have hd := D_pos (show 2*k ≤ a by omega)
  have hd' := D_pos (show 2*k ≤ n by omega)
  have hj := J_pos (show 1 ≤ k by omega)
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht := Theta_pos (show 1 ≤ k by omega) (show 2*k ≤ n by omega)
  have h₁ : ((n:ℝ)-1)*D a k ≤ ((b-1:ℕ):ℝ)*D n k := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ n by omega)]
    unfold D
    exact mul_le_mul (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr
      (Nat.choose_le_choose _ (by omega))) hd.le (by positivity)
  have h₂ : (n:ℝ)*K n k*(k*D a k) ≤ b*(((b-k:ℕ):ℝ)*S a k)*D n k := by
    rw [← Theta_mul (by omega)]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr hr) hi (by positivity) (by positivity)) hd'.le]
  apply le_of_mul_le_mul_right _ (show 0 < D n k * ((k:ℝ)^2 * J k) * D a k by positivity)
  linarith only [mul_le_mul_of_nonneg_right tt hd'.le,h₂,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (k:ℝ)^2 * J k by positivity),
    mul_le_mul_of_nonneg_right (error_bound hk (show 3*k ≤ n by omega)) (mul_pos hp hd).le]

def wCheck (k a b u : ℕ) :=
  decide (10*((b-k)*fastChoose (a-1) (k-1))*fastChoose (b-1-k) u <
    9*fastChoose (2*k-1) k * fastChoose (k-1) u * (k*fastChoose (a-1-k) (k-1)))

theorem missing_lt (hk : 3 ≤ k) (ha : 3*k ≤ a) (hl : a ≤ X.card) (hr : X.card ≤ b)
    (hu' : u < k) (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hx : x ∈ X) (hmax : MaxDegree F X x)
    (r : rCheck k a b = true) (w : wCheck k a b u = true) :
    (missing X k F x).card < weight (X.card-2*k) (k-u) := by
  by_contra! hw
  have hR := r_bound hk ha hl hr r
  have hR' : R X.card k < 1 := by linarith
  have hq := max_outside_P hk (by omega) hi hu hf hc hx hmax hR'
  rw [le_div_iff₀ (sub_pos.mpr hR')] at hq
  have g : weight (X.card-2*k) (k-u) ≤ (outside F x).card :=
    hw.trans (by rw [outside_eq (by omega) hx hu hc]; exact Nat.le_add_right ..)
  have wg : 9*(weight (X.card-2*k) (k-u):ℝ) ≤ 10*P X.card k := by
    linarith only [hq,Nat.cast_le (α := ℝ) |>.mpr g,
      mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) (outside F x).card)]
  have hw' := interval_weight (by omega) (by omega) hr hu' (by omega) wg
  simp only [wCheck,fastChoose_eq,decide_eq_true_eq] at w
  have ht : 10*(((b-k:ℕ):ℝ)*S a k)*(b-1-k).choose u <
      9*J k*(k-1).choose u*(k*D a k) := by
    unfold S J D
    exact_mod_cast w
  have hd : 0 < (k:ℝ)*D a k := mul_pos (Nat.cast_pos.mpr (by omega)) (D_pos (by omega))
  linarith only [ht,mul_le_mul_of_nonneg_right hw' hd.le,
    mul_le_mul_of_nonneg_right (interval_theta (by omega) ha hl hr)
      (Nat.cast_nonneg (α := ℝ) ((b-1-k).choose u))]

end Furedi.Small
