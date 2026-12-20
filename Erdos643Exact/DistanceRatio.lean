module

public import Erdos643Exact.PrefixBound

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Relating d = k−h to the disjointness parameters. -/

@[expose] public section

noncomputable section
namespace Furedi.Spectral
variable {n k h d : ℕ}

lemma compare_choose {a b : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i < d, ((a-i : ℕ) : ℝ) ≤ t * ((b-i : ℕ) : ℝ)) :
    (a.choose d : ℝ) ≤ t^d * b.choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ha := congrArg (fun l : ℕ => (l : ℝ)) (Nat.choose_succ_right_eq a d)
    have hb := congrArg (fun l : ℕ => (l : ℝ)) (Nat.choose_succ_right_eq b d)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ha hb
    apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ)+1 by positivity)
    rw [ha, mul_assoc (t^_), hb, pow_succ]
    have he := mul_le_mul (ih fun i hi => h i (by omega)) (h d (by omega))
      (Nat.cast_nonneg _) (by positivity)
    linarith only [he]

def tau (n k : ℕ) : ℝ := (n : ℝ) / k

lemma tau_pos (hk : 1 ≤ k) (hn : k ≤ n) : 0 < tau n k :=
  div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hk)

lemma D_weight (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) (hl : k ≤ 2*h) (hh : h < k) :
    D n k ≤ (2 * tau n k)^(k-h) * weight (n-2*k) h := by
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h' : k-h ≤ k-1 := by omega
  have he : D n k * (k-1).choose (k-h) =
      ((n-1-k).choose (k-h) : ℝ) * weight (n-2*k) h := by
    rw [D, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul h', weight,
      show n-1-k-(k-h) = n-2*k+h-1 by omega, show k-1-(k-h) = h-1 by omega,
      Nat.choose_symm_of_eq_add (n := n-2*k+h-1) (a := h-1) (b := n-2*k) (by omega)]
  have ht := tau_pos hk (show k ≤ n by omega)
  have he' : ((n-1-k).choose (k-h) : ℝ) ≤ (2*tau n k)^(k-h) * (k-1).choose (k-h) := by
    apply compare_choose (by positivity)
    intro i hi
    have h₁ : (k : ℝ) ≤ 2 * ((k-1-i : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ 2*(k-1-i) by omega)
    have h₂ : ((n-1-k-i : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    rw [tau]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left h₂ hp.le]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos h'))
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) (weight (n-2*k) h))]

lemma Theta_mul (hn : 2*k ≤ n) : Theta n k * D n k = K n k :=
  div_mul_cancel₀ _ (D_pos hn).ne'

lemma Theta_formula (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    Theta n k = (tau n k - 1) * (S n k / D n k) := by
  have hd := D_pos hn
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Theta,tau]
  field_simp
  linarith only [K_mul hk (show k ≤ n by omega)]

/-- Equation (7.3) using the bound from §6. -/
lemma J_distance (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) (hl : k ≤ 2*h) (hh : h < k)
    (hw : 9 * (weight (n-2*k) h : ℝ) ≤ 10 * P n k) :
    9 * J k ≤ 10 * Theta n k * (2*tau n k)^(k-h) := by
  have hd := D_pos (show 2*k ≤ n by omega)
  have hj := J_pos hk
  have ht := tau_pos hk (show k ≤ n by omega)
  rw [P, ← mul_div_assoc, le_div_iff₀ hj] at hw
  apply le_of_mul_le_mul_right _ hd
  have he := Theta_mul (show 2*k ≤ n by omega)
  rw [← he] at hw
  linarith only [mul_le_mul_of_nonneg_left (D_weight hk hn hl hh)
      (show 0 ≤ 9 * J k by positivity),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ (2 * tau n k)^(k-h) by positivity)]

lemma relax_clique (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (hu : (cliqueSize k h : ℝ) < 2 * (prefixFactor k : ℝ) * Theta n k) :
    (cliqueSize k h : ℝ) < 2 * (k+1 : ℝ) * Theta n k := by
  have ht := Theta_pos hk hn
  apply hu.trans_le
  have e : (prefixFactor k:ℝ) ≤ k+1 := by
    exact_mod_cast (show prefixFactor k ≤ k+1 by unfold prefixFactor; omega)
  gcongr

def MiddleTest (n k : ℕ) : Prop :=
  ∀ h, k ≤ 2*h → h < k →
    9 * (weight (n-2*k) h : ℝ) ≤ 10 * P n k →
    (cliqueSize k h : ℝ) < 2 * (prefixFactor k : ℝ) * Theta n k → False

theorem middle_of_test {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} (hk : 32 ≤ k) (hn : 3*k+2 ≤ X.card) (hn' : X.card ≤ k^3)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X) (hmax : MaxDegree F X x)
    (ht : MiddleTest X.card k) : (missing X k F x).card ≤ 1 := by
  by_contra! hm
  obtain ⟨h,hl,hh,hs,hw⟩ := large_intersection hk hn hx hu hf hc hm
  refine ht h hl hh ?_ (clique_upper hk hn hx hu hf hc hs hh hl hw)
  have hq := middle_centre hk (by omega) (R_middle hk (by omega) hn') hi hu hf hc hx hmax
  apply le_trans _ hq
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Nat.cast_le.mpr
  rw [outside_eq (by omega) hx hu hc]
  exact hw.trans (Nat.le_add_right _ _)

end Furedi.Spectral
