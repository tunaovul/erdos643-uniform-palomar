module

public import Erdos643Exact.SingleSide

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bounds using both endpoints of an isolated cover or one side of adjacent covers. -/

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

lemma side_score (hk : 4 ≤ k) (hs : Valid X k F W a t)
    (hj : Cover (common X k F y z) i j) (hl : Cover (common X k F y z) i l)
    (hne' : j ≠ l)
    (hc : (outside (common X k F y z) i).card ≤ (k-2)*M) :
    (∑ w ∈ X, joint X k F W w y z) ≤ 1+2*((k-1:ℕ):ℝ)*(k-2:ℕ)*M/(t*a) := by
  let G := outside (common X k F y z) i
  have hu : G ⊆ X.powersetCard (k-1) := (filter_subset ..).trans (filter_subset ..)
  have g : ∑ w ∈ X \ {i}, deg G w ≤ (k-2)*M*(k-1) :=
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
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold G at h
  linarith only [h]

lemma isolated_score (hk : 4 ≤ k) (hs : Valid X k F W a t)
    (ij : i ≠ j)
    (ha : Cover (common X k F y z) i j)
    (b : (outside (common X k F y z) i).card ≤ M)
    (c : (outside (common X k F y z) j).card ≤ M) :
    ∑ w ∈ X, joint X k F W w y z ≤ 4*M/(t*a) + 4*(M:ℝ)^2/a^2 := by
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
  have g : E.card ≤ 2*(M)^2 := by
    apply (card_union_le ..).trans
    rw [card_product,card_product,two_mul,sq M]
    exact Nat.add_le_add (Nat.mul_le_mul b c) (Nat.mul_le_mul c b)
  have ht := hs.ht
  let D := 2*(M:ℝ)/(t*a)+(M:ℝ)^2/a^2
  have hd : ∑ w ∈ X ∩ {i,j}, joint X k F W w y z ≤ 2*D := by
    have e : ((X ∩ {i,j}).card:ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card (inter_subset_right (s₁ := X) (s₂ := {i,j}))).trans
        ((card_insert_le ..).trans (by simp : ({j}:Finset V).card+1 ≤ 2))
    apply (sum_le_card_nsmul _ _ D ?_).trans
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right e (by unfold D; positivity)
    intro w hw
    obtain ⟨hw',h⟩ := mem_inter.mp hw
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact end_cost hk hs hw' ij c
    · exact end_cost hk hs hw' ij.symm b
  have ep := Nat.cast_le (α := ℝ) |>.mpr g
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at ep
  have f := h'.trans (div_le_div_of_nonneg_right ep (sq_nonneg a))
  rw [← sum_inter_add_sum_sdiff X {i,j}]
  apply (add_le_add hd f).trans
  unfold D
  exact le_of_eq (by ring)

end Weighted
end Furedi.Small
