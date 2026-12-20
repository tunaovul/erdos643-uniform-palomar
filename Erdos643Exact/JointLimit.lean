module

public import Erdos643Exact.CoverLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The weighted upper bound with a limit on four-set degrees. -/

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

variable {M : ℕ}

lemma small_side_lim (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (hj : Cover (common X k F y z) i j) (hl : Cover (common X k F y z) i l)
    (hne' : j ≠ l)
    (he : 2*((k-1:ℕ):ℝ)^2*(M:ℝ) ≤ a)
    (hc : (outside (common X k F y z) i).card ≤ (k-1)*M) :
    (∑ w ∈ X, joint X k F W w y z) ≤ 1+1/t := by
  let G := outside (common X k F y z) i
  have hu : G ⊆ X.powersetCard (k-1) := (filter_subset ..).trans (filter_subset ..)
  have g : ∑ w ∈ X \ {i}, deg G w ≤ (k-1)*M*(k-1) :=
    (sum_le_sum_of_subset sdiff_subset).trans ((sum_degrees hu).le.trans
      (Nat.mul_le_mul_right _ hc))
  apply le_trans (joint_out hs (k := 1) (A := {i}) (by simp))
  apply le_trans (add_le_add le_rfl (sum_le_sum fun w hw =>
    side_cost (F := F) (k := k) (y := y) (z := z) (i := i) (by omega)
      hs (mem_sdiff.mp hw).1 (by simpa using (mem_sdiff.mp hw).2) hj hl hne'))
  rw [← sum_div,← mul_sum,← Nat.cast_sum,Nat.cast_one]
  have h := Nat.cast_le (α := ℝ) |>.mpr g
  rw [Nat.cast_mul,Nat.cast_mul] at h
  have := hs.ha
  have ht := hs.ht
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) ht]
  unfold G at h
  linarith only [mul_le_mul_of_nonneg_right he ht.le,mul_le_mul_of_nonneg_right h ht.le]

lemma isolated_joint_lim (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (he : 2*((k-1:ℕ):ℝ)^2*(M:ℝ) ≤ a)
    (ha : Cover (common X k F y z) i j)
    (b : (outside (common X k F y z) i).card ≤ (k-1)^2*M)
    (c : (outside (common X k F y z) j).card ≤ (k-1)^2*M) :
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
  have g : E.card ≤ 2*((k-1)^2*M)^2 := by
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

lemma joint_no_cover_lim (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (he : 2*((k-1:ℕ):ℝ)^2*(M:ℝ) ≤ a)
    (he' : 2*((k-1:ℕ):ℝ)^4*((X.card-3).choose (k-5):ℝ) ≤ a)
    (hi : Meeting (common X k F y z))
    (lim : ∀ T : Finset V, T.card = 3 → (through (common X k F y z) T).card ≤ M)
    (ha : ∀ i j, ¬ Cover (common X k F y z) i j) :
    ∑ w ∈ X, joint X k F W w y z ≤ 2.5 := by
  let H := common X k F y z
  have hu : H ⊆ X.powersetCard (k-1) := filter_subset ..
  have hs₀ := hs.ha
  have g : 2*(H.card:ℝ) ≤ 3*a := by
    rcases no_pair_size_lim hk hu hi lim ha with h|h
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

lemma joint_adjacent_lim (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (he : 2*((k-1:ℕ):ℝ)^2*(M:ℝ) ≤ a)
    (hi : Meeting (common X k F y z))
    (lim : ∀ T : Finset V, T.card = 3 → (through (common X k F y z) T).card ≤ M) (hc : Cover (common X k F y z) i j)
    (ht : 1.6 ≤ t)
    (hd : Cover (common X k F y z) i l) (hne : l ≠ j) :
    ∑ w ∈ X, joint X k F W w y z ≤ 2.5 := by
  by_cases ha : Cover (common X k F y z) j l
  · apply (triangle_joint (by omega) hs hc hd ha).trans
    apply max_le (by norm_num)
    rw [div_le_iff₀ (pow_pos hs.ht _)]
    linarith only [pow_le_pow_left₀ (by norm_num) ht 2]
  apply (small_side_lim hk hs hc hd hne.symm he (cover_small_lim hk (filter_subset ..) hi lim hc hd hne.symm ha)).trans
  rw [← le_sub_iff_add_le',div_le_iff₀ hs.ht]
  linarith only [ht]

theorem joint_of_scale_lim (hk : 5 ≤ k) (hf : Admissible F) (hs' : Valid X k F W a t)
    (e : 2*((k-1:ℕ):ℝ)^2*(M:ℝ) ≤ a)
    (e' : 2*((k-1:ℕ):ℝ)^4*((X.card-3).choose (k-5):ℝ) ≤ a)
    (lim : ∀ y z, ∀ T : Finset V, T.card = 3 → (through (common X k F y z) T).card ≤ M)
    (ht : 1.6 ≤ t) (y z : V) (hne : y ≠ z) :
    ∑ w ∈ X, joint X k F W w y z ≤ 2.5 := by
  let H := common X k F y z
  have hu : H ⊆ X.powersetCard (k-1) := filter_subset ..
  have hi : Meeting H := fun _ a _ b => common_inter (by omega) hf hne a b
  specialize lim y z
  by_cases h : ∀ i j, ¬ Cover H i j
  · exact joint_no_cover_lim hk hs' e e' hi lim h
  push Not at h
  obtain ⟨i,j,hc⟩ := h
  by_cases a : ∀ l, l ≠ i → ¬ Cover H j l
  · by_cases b : ∀ l, l ≠ j → ¬ Cover H i l
    · exact isolated_joint_lim hk hs' e hc (isolated_side_lim hk hu hi lim hc a)
        (isolated_side_lim hk hu hi lim (cover_swap hc) b)
    push Not at b
    obtain ⟨l,ne,hd⟩ := b
    exact joint_adjacent_lim hk hs' e hi lim hc ht hd ne
  push Not at a
  obtain ⟨l,ne,hd⟩ := a
  exact joint_adjacent_lim hk hs' e hi lim (cover_swap hc) ht hd ne



end Weighted
end Furedi.Small

