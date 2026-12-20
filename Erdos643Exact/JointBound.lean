module

public import Erdos643Exact.JointCover

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The joint sum is at most three for every pair of distinct points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

lemma joint_no_cover (hk : 5 ≤ k) (hs : 0 < s)
    (he : 5*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ s)
    (he' : 2*((k-1:ℕ):ℝ)^4*((X.card-3).choose (k-5):ℝ) ≤ s)
    (hi : Meeting (common X k F y z))
    (ha : ∀ i j, ¬ Cover (common X k F y z) i j) :
    ∑ w ∈ X, joint X k F s w y z ≤ 3 := by
  let H := common X k F y z
  have hu : H ⊆ X.powersetCard (k-1) := filter_subset ..
  have g : 5*(H.card:ℝ) ≤ 3*s := by
    rcases no_pair_size hk hu hi ha with h|h
    · have h' := Nat.cast_le (α := ℝ) |>.mpr h
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h'
      linarith only [h',he]
    · have h' := Nat.cast_le (α := ℝ) |>.mpr h
      simp only [Nat.cast_mul,Nat.cast_pow] at h'
      linarith only [h',he',hs]
  have h : ∀ w ∈ X, records H w ⊆ H ×ˢ H := fun _ _ => filter_subset ..
  apply (joint_sum_bound (by omega) hs (Subset.refl _) h).trans
  rw [card_product,Nat.cast_mul,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) g 2,sq_nonneg s]

lemma joint_adjacent (hk : 5 ≤ k) (hs : 0 < s)
    (he : 5*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ s)
    (hi : Meeting (common X k F y z)) (hc : Cover (common X k F y z) i j)
    (hd : Cover (common X k F y z) i l) (hne : l ≠ j) :
    ∑ w ∈ X, joint X k F s w y z ≤ 3 := by
  by_cases ha : Cover (common X k F y z) j l
  · exact triangle_joint hk hs hc hd ha
  exact small_side hk hs he (cover_small hk (filter_subset ..) hi hc hd hne.symm ha)

theorem joint_of_scale (hk : 5 ≤ k) (hf : Admissible F) (hs' : 0 < s)
    (e : 5*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ s)
    (e' : 2*((k-1:ℕ):ℝ)^4*((X.card-3).choose (k-5):ℝ) ≤ s)
    (y z : V) (hne : y ≠ z) :
    ∑ w ∈ X, joint X k F s w y z ≤ 3 := by
  let H := common X k F y z
  have hu : H ⊆ X.powersetCard (k-1) := filter_subset ..
  have hi : Meeting H := fun _ a _ b => common_inter (by omega) hf hne a b
  by_cases h : ∀ i j, ¬ Cover H i j
  · exact joint_no_cover hk hs' e e' hi h
  push Not at h
  obtain ⟨i,j,hc⟩ := h
  by_cases a : ∀ l, l ≠ i → ¬ Cover H j l
  · by_cases b : ∀ l, l ≠ j → ¬ Cover H i l
    · exact isolated_joint hk hs' e hc (isolated_side hk hu hi hc a)
        (isolated_side hk hu hi (cover_swap hc) b)
    push Not at b
    obtain ⟨l,ne,hd⟩ := b
    exact joint_adjacent hk hs' e hi hc hd ne
  push Not at a
  obtain ⟨l,ne,hd⟩ := a
  exact joint_adjacent hk hs' e hi (cover_swap hc) hd ne


theorem joint_bound (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hf : Admissible F) (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (k-2))
    (y z : V) (hne : y ≠ z) :
    ∑ w ∈ X, joint X k F (k*s) w y z ≤ 3 := by
  have hs' := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (show 0 < k by omega)) hs
  obtain ⟨e,_,e'⟩ := column_scale hk ht hn hs he
  apply joint_of_scale (by omega) hf hs' _ e' y z hne
  linarith only [e,show 0 ≤ ((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) by positivity]

end Furedi.Small
