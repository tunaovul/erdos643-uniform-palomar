module

public import Erdos643Exact.WeightedTriangle

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A small side shares two points, so every partner contains the other cover point. -/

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

lemma side_cost (hk : 4 ≤ k) (hs : Valid X k F W a t) (hw : w ∈ X) (hne : w ≠ i)
    (hj : Cover (common X k F y z) i j) (hl : Cover (common X k F y z) i l)
    (hne' : j ≠ l) :
    joint X k F W w y z ≤
      2*(deg (outside (common X k F y z) i) w:ℝ)/(t*a) := by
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
  have h : pairs C ⊆ (L ×ˢ (B.filter (i ∈ ·))) ∪ ((A.filter (i ∈ ·)) ×ˢ L) := by
    intro r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨u,v⟩ := mem_product.mp e
    by_cases hh : i ∈ r.1
    · exact mem_union_right _ (mk_mem_product (mem_filter.mpr ⟨(mem_inter.mp u).1,hh⟩)
        (mem_outside.mpr ⟨v,disjoint_left.mp g hh⟩))
    have h' : i ∈ r.2 := by
      by_contra h₀
      have aux (b : V) (hb : b ≠ w) (hc : Cover (common X k F y z) i b) : False := by
        have aux' (T : Finset V) (ht : T ∈ C) (hi : i ∉ T) : b ∈ T := by
          have e := hc _ (common_row hk hw ht).2
          simpa [hb,hne.symm,hi] using e
        exact disjoint_left.mp g (aux' _ u hh) (aux' _ v h₀)
      by_cases ne : j = w
      · exact aux l (by rintro rfl; contradiction) hl
      exact aux j ne hj
    exact mem_union_left _ (mk_mem_product (mem_outside.mpr ⟨u,hh⟩)
      (mem_filter.mpr ⟨(mem_inter.mp v).2,h'⟩))
  have h' := (card_le_card h).trans (card_union_le ..)
  rw [card_product,card_product] at h'
  have g : ((pairs C).card:ℝ) ≤ d*degree B i + degree A i*d := by
    have h₀ := Nat.cast_le (α := ℝ) |>.mpr h'
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at h₀
    exact h₀.trans (add_le_add
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)))
  have ha := hs.ha
  have ht := hs.ht
  rw [joint_eq,div_le_div_iff₀ (mul_pos (hs.pos ..) (hs.pos ..)) (by positivity)]
  have g₁ := mul_le_mul (hs.deg w y i) (hs.base w z) ha.le (hs.pos ..).le
  have g₂ := mul_le_mul (hs.deg w z i) (hs.base w y) ha.le (hs.pos ..).le
  unfold C A B at g
  unfold d at *
  linarith only [mul_le_mul_of_nonneg_right g (mul_pos ht ha).le,
    mul_le_mul_of_nonneg_left g₁ (Nat.cast_nonneg (α := ℝ) (deg (outside (common X k F y z) i) w)),
    mul_le_mul_of_nonneg_left g₂ (Nat.cast_nonneg (α := ℝ) (deg (outside (common X k F y z) i) w))]

lemma small_side (hk : 5 ≤ k) (hs : Valid X k F W a t)
    (hj : Cover (common X k F y z) i j) (hl : Cover (common X k F y z) i l)
    (hne' : j ≠ l)
    (he : 2*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ a)
    (hc : (outside (common X k F y z) i).card ≤ (k-1)*(X.card-2).choose (k-4)) :
    (∑ w ∈ X, joint X k F W w y z) ≤ 1+1/t := by
  let G := outside (common X k F y z) i
  have hu : G ⊆ X.powersetCard (k-1) := (filter_subset ..).trans (filter_subset ..)
  have g : ∑ w ∈ X \ {i}, deg G w ≤ (k-1)*(X.card-2).choose (k-4)*(k-1) :=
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

end Weighted
end Furedi.Small

