module

public import Erdos643Exact.LocalScale

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The first term in (8.5) is at most 10k²/v. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Local

lemma scaled_threshold {v k b t m s d f : ℝ}
    (hv : 0 ≤ v) (hk : 1 ≤ k) (hb : 0 ≤ b) (hb' : b ≤ k)
    (ht : 0 ≤ t) (hm : 4*v^2 ≤ m) (hs : s = d + b*(b*f)) (hf : 0 ≤ f)
    (h₃ : d ≤ 1+21/10*t^2*m) (h₄ : f ≤ 1+21/10*t^3*m)
    (h₁ : v*t ≤ 101/100*k) (h₂ : k^2*t ≤ 101/100) :
    v^2*s ≤ 5*k^2*m := by
  have hm' : 0 ≤ m := (by positivity : 0 ≤ 4*v^2).trans hm
  have hd : s ≤ 1+21/10*t^2*m + k^2*(1+21/10*t^3*m) := by
    rw [hs,← mul_assoc,← sq]
    exact add_le_add h₃ (mul_le_mul (pow_le_pow_left₀ hb hb' 2) h₄ hf (sq_nonneg _))
  have h := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hv ht) h₁ 2)
    (add_le_add_right h₂ (1:ℝ)) (by positivity) (sq_nonneg _)
  have h' : 1 ≤ k^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg v),
    mul_le_mul_of_nonneg_right h hm',mul_le_mul_of_nonneg_left hm (sq_nonneg k),
    mul_le_mul_of_nonneg_right h' (sq_nonneg v),
    show 0 ≤ k^2*m by positivity]

variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k : ℕ}

lemma local_bounds (hk : 32 ≤ k) (hn : k^3 < X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : 2 ≤ (missing X k F x).card) :
    (X.card-1)^2 * threshold (outside F x) k ≤ 5*k^2*(missing X k F x).card ∧
      500*(X.card-1)*(heavy X k F x 2).card ≤ 1003*(k-1)*(missing X k F x).card := by
  obtain ⟨t,ht,hp,he,ht₂,ht₁⟩ := local_scale hk hn
  have hv := cube_space hk hn
  have h : k ≤ X.card-2*k := by omega
  have h₃ := geometric_branch h hx hu hf (show 2 ≤ 3 by decide) (by omega) ht hp ht₁
  have h₄ := geometric_branch h hx hu hf (show 2 ≤ 4 by decide) (by omega) ht hp ht₁
  have h₂ := geometric_heavy (F := F) (x := x) h (show 2 ≤ 2 by decide) (by omega) ht hp
  have h₅ := (five_large (show 100 ≤ X.card-1 by omega) (show X.card-1 ≤ 2*(X.card-2*k+1)
    by omega)).trans (missing_five hk hn hx hu hf hc hm)
  constructor
  · have h₀ : ((k-1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le ..)
    have e := scaled_threshold (v := ((X.card-1 : ℕ) : ℝ)) (k := k)
      (b := ((k-2 : ℕ) : ℝ)) (m := (missing X k F x).card) (s := threshold (outside F x) k)
      (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (by omega)) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.sub_le ..)) ht (by exact_mod_cast h₅)
      (d := maxThrough (outside F x) 3) (f := maxThrough (outside F x) 4)
      (by simp [threshold]) (Nat.cast_nonneg _) h₃ h₄
      (by linarith only [he,h₀,Nat.cast_nonneg (α := ℝ) k]) ht₂
    exact_mod_cast e
  · norm_num at h₂
    have e : 500*((X.card-1 : ℕ) : ℝ)*(heavy X k F x 2).card ≤
        1003*((k-1 : ℕ) : ℝ)*(missing X k F x).card := by
      linarith only [mul_le_mul_of_nonneg_right he
        (Nat.cast_nonneg (α := ℝ) (missing X k F x).card),
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (X.card-1))]
    exact_mod_cast e

end Furedi.Local
