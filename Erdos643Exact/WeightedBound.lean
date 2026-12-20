module

public import Erdos643Exact.WeightedSide

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combined joint upper bound at the rank-eight scale. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

lemma isolated_joint (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (he : 2*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ a)
    (ha : Cover (common X k F y z) i j)
    (b : (outside (common X k F y z) i).card ≤ (k-1)^2*(X.card-2).choose (k-4))
    (c : (outside (common X k F y z) j).card ≤ (k-1)^2*(X.card-2).choose (k-4)) :
    ∑ w ∈ X, joint X k F W w y z ≤ 2.5 := by
  have hs₀ := hs.ha
  let H := common X k F y z
  let A := outside H i
  let B := outside H j
  let E := (A ×ˢ B) ∪ (B ×ˢ A)
  have h : ∀ w ∈ X \ {i,j}, records H w ⊆ E := by
    intro w hw r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨u,v⟩ := mem_product.mp e
    have d : ∀ t ∈ ({i,j}:Finset V), t ∈ r.1 → t ∉ r.2 := by
      intro t ht h₁ h₂
      have h : t ∈ ({w}:Finset V) := g ▸ mem_inter.mpr ⟨h₁,h₂⟩
      exact (mem_sdiff.mp hw).2 ((mem_singleton.mp h) ▸ ht)
    have ai := d i (by simp)
    have aj := d j (by simp)
    have a₁ := ha _ u
    have a₂ := ha _ v
    simp only [E,A,B,mem_union,mem_product,mem_outside,u,v,true_and]
    tauto
  have h' := joint_sum_bound (by omega : 4 ≤ k) hs sdiff_subset h
  have g : E.card ≤ 2*((k-1)^2*(X.card-2).choose (k-4))^2 := by
    apply (card_union_le ..).trans
    rw [card_product,card_product,two_mul,sq ((k-1)^2*_)]
    exact Nat.add_le_add (Nat.mul_le_mul b c) (Nat.mul_le_mul c b)
  have e : (E.card:ℝ)/a^2 ≤ 0.5 := by
    rw [div_le_iff₀ (by positivity)]
    have e' := Nat.cast_le (α := ℝ) |>.mpr g
    push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at e'
    linarith only [e',pow_le_pow_left₀ (by positivity) he 2,sq_nonneg a]
  have d : ({i,j}:Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
  exact (joint_out hs d).trans (by norm_num; linarith only [h',e])

lemma joint_no_cover (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (he : 2*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ a)
    (he' : 2*((k-1:ℕ):ℝ)^4*((X.card-3).choose (k-5):ℝ) ≤ a)
    (hi : Meeting (common X k F y z))
    (ha : ∀ i j, ¬ Cover (common X k F y z) i j) :
    ∑ w ∈ X, joint X k F W w y z ≤ 2.5 := by
  let H := common X k F y z
  have hu : H ⊆ X.powersetCard (k-1) := filter_subset ..
  have hs₀ := hs.ha
  have g : 2*(H.card:ℝ) ≤ 3*a := by
    rcases no_pair_size hk hu hi ha with h|h
    · have h' := Nat.cast_le (α := ℝ) |>.mpr h
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h'
      linarith only [h',he]
    · have h' := Nat.cast_le (α := ℝ) |>.mpr h
      simp only [Nat.cast_mul,Nat.cast_pow] at h'
      linarith only [h',he',hs₀]
  have h : ∀ w ∈ X, records H w ⊆ H ×ˢ H := fun _ _ => filter_subset ..
  apply (joint_sum_bound (by omega) hs (Subset.refl _) h).trans
  rw [card_product,Nat.cast_mul,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) g 2,sq_nonneg a]

lemma joint_adjacent (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (he : 2*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ a)
    (hi : Meeting (common X k F y z)) (hc : Cover (common X k F y z) i j)
    (ht : 1.6 ≤ t)
    (hd : Cover (common X k F y z) i l) (hne : l ≠ j) :
    ∑ w ∈ X, joint X k F W w y z ≤ 2.5 := by
  by_cases ha : Cover (common X k F y z) j l
  · apply (triangle_joint (by omega) hs hc hd ha).trans
    apply max_le (by norm_num)
    rw [div_le_iff₀ (pow_pos hs.ht _)]
    linarith only [pow_le_pow_left₀ (by norm_num) ht 2]
  apply (small_side hk hs hc hd hne.symm he (cover_small hk (filter_subset ..) hi hc hd hne.symm ha)).trans
  rw [← le_sub_iff_add_le',div_le_iff₀ hs.ht]
  linarith only [ht]

theorem joint_of_scale (hk : 5 ≤ k) (hf : Admissible F) (hs' : Valid X k F W a t)
    (e : 2*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ a)
    (e' : 2*((k-1:ℕ):ℝ)^4*((X.card-3).choose (k-5):ℝ) ≤ a)
    (ht : 1.6 ≤ t) (y z : V) (hne : y ≠ z) :
    ∑ w ∈ X, joint X k F W w y z ≤ 2.5 := by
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
    exact joint_adjacent hk hs' e hi hc ht hd ne
  push Not at a
  obtain ⟨l,ne,hd⟩ := a
  exact joint_adjacent hk hs' e hi (cover_swap hc) ht hd ne



end Weighted
end Furedi.Small
