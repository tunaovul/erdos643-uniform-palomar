module

public import Erdos643Exact.IncidentSize

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The lower bound on good pairs in §8 Step 2. -/

@[expose] public section

open Finset
namespace Furedi.Local
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k : ℕ} {κ : ℝ}

lemma good_lower (hk : 32 ≤ k) (hn : k^3 < X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hκ : κ ≤ 5/2) (hm : 8*κ*(missing X k F x).card ≤ S X.card k)
    (he : ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card * S X.card k ≤
      κ * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card) :
    ((k-1)*(k-1)-3) * (missing X k F x).card ≤
      (k-1) * ∑ a ∈ regular X k F x, (good F x a).card := by
  have hv := cube_space hk hn
  have hn' : 2*k+1 ≤ X.card := by omega
  have hd := mixed_bound (by omega : 2 ≤ k) hn' hx hu hf
  rw [regular,card_sdiff_of_subset exceptional_sub,card_erase_of_mem hx] at hd
  have hg := incident_bound (by omega : 2 ≤ k) hn' hx hu hf hc hi
  refine incidence_arithmetic hk rfl hv ?_ ?_ hd hg
  · have e : 8 * ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card ≤ ((X.card-1 : ℕ) : ℝ) := by
      apply le_of_mul_le_mul_right _ (S_pos (show k ≤ X.card by omega))
      linarith only [he,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (X.card-1))]
    exact_mod_cast e
  · have e := mul_le_mul_of_nonneg_right hκ (show 0 ≤ ((X.card-1 : ℕ) : ℝ) *
        (missing X k F x).card by positivity)
    unfold S at he
    have hh : 2 * ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card * (X.card-1).choose (k-1) ≤
        5 * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card := by linarith only [he,e]
    exact_mod_cast hh

end Furedi.Local
