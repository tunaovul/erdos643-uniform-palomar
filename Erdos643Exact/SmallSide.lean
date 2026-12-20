module

public import Erdos643Exact.Records

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An economical bound when the number of common completions avoiding
one point is small. One denominator pays for the unrestricted partner. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}


lemma side_cost (hk : 4 ≤ k) (hs : 0 < s) (hw : w ∈ X) (hne : w ≠ i) :
    joint X k F s w y z ≤
      2*(deg (outside (common X k F y z) i) w:ℝ)/(0.4*s) := by
  let A := col X k F w y
  let B := col X k F w z
  let C := A ∩ B
  let L := outside C i
  let d := deg (outside (common X k F y z) i) w
  have hd : L.card ≤ d := by
    apply card_le_card_of_injOn (insert w)
    · intro T ht
      obtain ⟨ht,he⟩ := mem_outside.mp ht
      exact mem_filter.mpr ⟨mem_outside.mpr ⟨(common_row hk hw ht).2,
        by simp [hne.symm,he]⟩,mem_insert_self ..⟩
    · intro T ht U hu e
      simpa [(common_row hk hw (mem_outside.mp ht).1).1,
        (common_row hk hw (mem_outside.mp hu).1).1] using
        congrArg (fun T : Finset V => T.erase w) e
  have h : pairs C ⊆ (L ×ˢ B) ∪ (A ×ˢ L) := by
    intro r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨a,b⟩ := mem_product.mp e
    by_cases hh : i ∈ r.1
    · exact mem_union_right _ (mk_mem_product (mem_inter.mp a).1
        (mem_outside.mpr ⟨b,disjoint_left.mp g hh⟩))
    exact mem_union_left _ (mk_mem_product (mem_outside.mpr ⟨a,hh⟩) (mem_inter.mp b).2)
  have h' := (card_le_card h).trans (card_union_le ..)
  rw [card_product,card_product] at h'
  have g : ((pairs C).card:ℝ) ≤ d*(denom s B) + (denom s A)*d := by
    have h₀ := Nat.cast_le (α := ℝ) |>.mpr h'
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at h₀
    exact h₀.trans (add_le_add
      (mul_le_mul (Nat.cast_le.mpr hd) (le_max_left ..) (by positivity) (by positivity))
      (mul_le_mul (le_max_left ..) (Nat.cast_le.mpr hd) (by positivity) (denom_pos hs _).le))
  rw [joint_eq,div_le_div_iff₀ (mul_pos (denom_pos hs _) (denom_pos hs _)) (by positivity)]
  change ((pairs C).card:ℝ)*(0.4*s) ≤ 2*d*(denom s A*denom s B)
  have a : 0.4*s ≤ denom s A := le_max_right ..
  have b : 0.4*s ≤ denom s B := le_max_right ..
  linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ 0.4*s by positivity),
    mul_le_mul_of_nonneg_right a (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (denom_pos hs B).le),
    mul_le_mul_of_nonneg_right b (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (denom_pos hs A).le)]

lemma small_side (hk : 5 ≤ k) (hs : 0 < s)
    (he : 5*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ s)
    (hc : (outside (common X k F y z) i).card ≤ (k-1)*(X.card-2).choose (k-4)) :
    (∑ w ∈ X, joint X k F s w y z) ≤ 3 := by
  let G := outside (common X k F y z) i
  have hu : G ⊆ X.powersetCard (k-1) := (filter_subset ..).trans (filter_subset ..)
  have g : ∑ w ∈ X \ {i}, deg G w ≤ (k-1)*(X.card-2).choose (k-4)*(k-1) :=
    (sum_le_sum_of_subset sdiff_subset).trans ((sum_degrees hu).le.trans
      (Nat.mul_le_mul_right _ hc))
  apply le_trans (joint_out hs (k := 1) (A := {i}) (by simp))
  apply le_trans (add_le_add le_rfl (sum_le_sum fun w hw =>
    side_cost (F := F) (k := k) (y := y) (z := z) (i := i) (by omega)
      hs (mem_sdiff.mp hw).1 (by simpa using (mem_sdiff.mp hw).2)))
  rw [← sum_div,← mul_sum,← Nat.cast_sum,Nat.cast_one]
  have h := Nat.cast_le (α := ℝ) |>.mpr g
  rw [Nat.cast_mul,Nat.cast_mul] at h
  apply le_trans (b := (1:ℝ)+2) _ (by norm_num)
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  unfold G at h
  linarith only [he,h,hs]

end Furedi.Small
