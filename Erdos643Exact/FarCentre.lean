module

public import Erdos643Exact.FarSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Proposition 10 without the interval computation of Part C. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral

variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k n : ℕ} {x : V}

/-- The ceiling of (4/5) k⁷. -/
def farLimit (k : ℕ) := (4*k^7+4)/5

lemma far_limit_bound (hk : 32 ≤ k) (hn : n ≤ farLimit k) :
    (n : ℝ) ≤ 801/1000 * (k : ℝ)^7 := by
  have h₁ : 4000 ≤ k^7 := le_trans (by decide : 4000 ≤ 32^7) (Nat.pow_le_pow_left hk 7)
  unfold farLimit at hn
  have h₂ : 1000*n ≤ 801*k^7 := by omega
  have h₃ : 1000*(n : ℝ) ≤ 801*(k : ℝ)^7 := by exact_mod_cast h₂
  linarith

lemma far_J (hk : 32 ≤ k) (hn : n ≤ farLimit k) : 20000 * (n : ℝ) ≤ J k := by
  have h : (32 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : (32 : ℝ)^5 ≤ (k : ℝ)^5 := pow_le_pow_left₀ (by norm_num) h 5
  linarith only [far_limit_bound hk hn,J_large hk,
    mul_le_mul_of_nonneg_right h' (show (0 : ℝ) ≤ (k : ℝ)^7 by positivity),
    show (0 : ℝ) ≤ (k : ℝ)^7 by positivity]

lemma far_R (hk : 32 ≤ k) (hn : k^3 < n) (hn' : n ≤ farLimit k) :
    R n k ≤ 19/20 := by
  have h := cube_lower hk hn
  have h' := Nat.mul_le_mul_left (32*k) hk
  have hn₀ : 2*k+1 ≤ n := by omega
  have hj := J_pos (show 1 ≤ k by omega)
  have hg := G_pos (show 3 ≤ k by omega) hn₀
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs := S_pos (show k ≤ n by omega)
  have hd := D_pos (show 2*k ≤ n by omega)
  have a : ((n : ℝ)-1) / D n k ≤ 1/100 := by
    rw [div_le_iff₀ hd]
    linarith only [D_ge_J (show 1 ≤ k by omega) (show 3*k ≤ n by omega),
      far_J hk hn', Nat.cast_nonneg (α := ℝ) n]
  have b : n * ((n : ℝ)-k) * S n k / ((k : ℝ)^2 * J k * G n k) ≤ 94/100 := by
    rw [div_le_iff₀ (by positivity)]
    have i : (n : ℝ) * ((n : ℝ)-k) ≤ (801/1000)^2 * (k : ℝ)^14 := by
      have e := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) (far_limit_bound hk hn') 2
      linarith only [e, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp.le]
    have j : 31^2 * S n k ≤ 32^2 * G n k := by linarith only [far_D hk hn, far_G hk hn]
    have p := mul_le_mul_of_nonneg_right i hs.le
    have q := mul_le_mul_of_nonneg_right j (show (0 : ℝ) ≤ (k : ℝ)^14 by positivity)
    have r := mul_le_mul_of_nonneg_right (J_large hk)
      (show (0 : ℝ) ≤ (k : ℝ)^2 * G n k by positivity)
    linarith only [p,q,r,show 0 ≤ (k : ℝ)^14 * G n k by positivity]
  rw [R_formula (by omega) hn₀]
  linarith only [a,b]

lemma far_P (hk : 32 ≤ k) (hn : k^3 < n) (hn' : n ≤ farLimit k) :
    20000 * P n k ≤ S n k := by
  have h := cube_lower hk hn
  have h' := Nat.mul_le_mul_left (32*k) hk
  have hj := J_pos (show 1 ≤ k by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs := S_pos (show k ≤ n by omega)
  have e : 20000 * ((n : ℝ)-k) ≤ k * J k := by
    linarith only [far_J hk hn',mul_le_mul_of_nonneg_right hk' hj.le,hk']
  apply le_of_mul_le_mul_right _ (show 0 < (k : ℝ) * J k by positivity)
  rw [mul_assoc, P_formula (by omega) (by omega)]
  linarith only [mul_le_mul_of_nonneg_right e hs.le]

/-- Proposition 10 with the original constant 0.001. -/
theorem far_centre (hk : 32 ≤ k) (hn : k^3 < X.card) (hn' : X.card ≤ farLimit k)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X) (hmax : MaxDegree F X x) :
    1000 * ((outside F x).card : ℝ) ≤ S X.card k := by
  have h := cube_lower hk hn
  have h' := Nat.mul_le_mul_left (32*k) hk
  have hr := far_R hk hn hn'
  have hr' : R X.card k < 1 := by linarith
  have hq := max_outside_P (by omega) (by omega) hi hu hf hc hx hmax hr'
  rw [le_div_iff₀ (sub_pos.mpr hr')] at hq
  linarith only [far_P hk hn hn', hq, mul_le_mul_of_nonneg_left hr
    (Nat.cast_nonneg (α := ℝ) (outside F x).card)]

end Furedi.Spectral
