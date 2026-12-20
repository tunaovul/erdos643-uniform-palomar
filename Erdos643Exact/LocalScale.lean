module

public import Erdos643Exact.GoodUpper

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Scale and size estimates for (8.5). -/

@[expose] public section

noncomputable section
namespace Furedi.Local
variable {n k v c : ℕ}

lemma five_large (hv : 100 ≤ v) (hc : v ≤ 2*(c+1)) :
    4 * v^2 ≤ weight c 5 := by
  have h := Nat.pow_sub_le_descFactorial (c+4) 4
  rw [Nat.descFactorial_eq_factorial_mul_choose,show c+4+1-4=c+1 by omega,
    show Nat.factorial 4 = 24 by decide] at h
  have h' : v^4 ≤ 16 * ((c+1)^4) := by
    simpa [Nat.mul_pow] using Nat.pow_le_pow_left hc 4
  have hh : 10000 * v^2 ≤ v^4 := by
    rw [show v^4 = v^2 * v^2 by ring]
    exact Nat.mul_le_mul_right (v^2) (Nat.pow_le_pow_left hv 2)
  rw [weight,show c+5-1=c+4 by omega,Nat.choose_symm_add]
  omega

lemma local_scale (hk : 32 ≤ k) (hn : k^3 < n) :
    ∃ t : ℝ, 0 ≤ t ∧
      ((k-1 : ℕ) : ℝ) ≤ t * (((n-2*k : ℕ) : ℝ)+1) ∧
      ((n-1 : ℕ) : ℝ)*t ≤ 1003/1000 * ((k-1 : ℕ) : ℝ) ∧
      (k:ℝ)^2 * t ≤ 101/100 ∧ (k:ℝ)*t ≤ 1/21 := by
  have hv := cube_space hk hn
  let v : ℝ := ((n-1 : ℕ) : ℝ)
  let p : ℝ := ((k-1 : ℕ) : ℝ)
  let t := 1003/1000*p/v
  have hv' : 0 < v := Nat.cast_pos.mpr (by omega)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have ht : 0 ≤ t := by unfold t; positivity
  have he : v*t = 1003/1000 * p := by unfold t; field_simp
  have hk' : (32:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (k:ℝ)^3 ≤ v := by unfold v; exact_mod_cast (show k^3 ≤ n-1 by omega)
  have h₂ : p ≤ k := Nat.cast_le.mpr (Nat.sub_le ..)
  have h₃ : (k:ℝ)^2 * t ≤ 101/100 := by
    apply le_of_mul_le_mul_right _ hv'
    linarith only [h₁, hv',mul_le_mul_of_nonneg_left h₂ (sq_nonneg (k:ℝ)),
      congrArg (fun a : ℝ => (k:ℝ)^2 * a) he]
  refine ⟨t,ht,?_,he.le,h₃,?_⟩
  · have h : 1000*v ≤ 1003 * (((n-2*k : ℕ) : ℝ)+1) := by
      unfold v
      exact_mod_cast (show 1000*(n-1) ≤ 1003*(n-2*k+1) by omega)
    change p ≤ _
    apply le_of_mul_le_mul_right _ hv'
    linarith only [mul_le_mul_of_nonneg_left h hp,
      congrArg (fun a : ℝ => a * (((n-2*k : ℕ) : ℝ)+1)) he]
  · linarith only [h₃,mul_le_mul_of_nonneg_right hk' (show 0 ≤ (k:ℝ)*t by positivity)]

lemma far_space_strong (hk : 32 ≤ k) (hn : Spectral.farLimit k ≤ n) :
    1000*k^2 ≤ n-1 := by
  have h : 2000*k^2 ≤ k^7 := by
    rw [show k^7 = k^5 * k^2 by ring]
    exact Nat.mul_le_mul_right _ ((by decide : 2000 ≤ 32^5).trans (Nat.pow_le_pow_left hk 5))
  have h' := Nat.pow_le_pow_left hk 2
  unfold Spectral.farLimit at hn
  omega

end Furedi.Local
