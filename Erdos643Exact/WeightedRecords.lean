module

public import Erdos643Exact.WeightedUpper

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Charge a collection of records or a fixed set of points. -/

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

lemma joint_sum_bound (hk : 4 ≤ k) (hs : Valid X k F W a t) (hU : U ⊆ X)
    {E : Finset (Rows V)} (he : ∀ w ∈ U, records (common X k F y z) w ⊆ E) :
    (∑ w ∈ U, joint X k F W w y z) ≤ (E.card:ℝ)/a^2 := by
  have hg := record_sum he
  apply le_trans (b := ∑ w ∈ U, ((records (common X k F y z) w).card:ℝ)/a^2)
  · apply sum_le_sum
    intro w hw
    rw [joint_eq,sq]
    have := hs.ha
    apply div_le_div₀ (by positivity) (Nat.cast_le.mpr (record_bound hk (hU hw))) (by positivity)
    exact mul_le_mul (hs.base ..) (hs.base ..) (by positivity) (hs.pos ..).le
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hg) (sq_nonneg _)

lemma joint_out {A : Finset V} (hs : Valid X n F W a t) (hc : A.card ≤ k) :
    (∑ w ∈ X, joint X n F W w y z) ≤ k + ∑ w ∈ X \ A, joint X n F W w y z := by
  have h := sum_le_card_nsmul (X ∩ A) _ 1 fun w _ => joint_one hs w y z
  rw [nsmul_eq_mul,mul_one] at h
  have e := sum_inter_add_sum_sdiff X A (fun w => joint X n F W w y z)
  exact e.ge.trans (add_le_add (h.trans (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hc))) le_rfl)



lemma cover_cost (hk : 4 ≤ k) (hs : Valid X k F W a t)
    (hc : Cover (common X k F y z) j l) (hw : w ∈ X) (hj : w ≠ j) (hl : w ≠ l) :
    joint X k F W w y z ≤ 2/t^2 := by
  let A := col X k F w y
  let B := col X k F w z
  let C := A ∩ B
  have h (S : Finset V) (hS : S ∈ C) : j ∈ S ∨ l ∈ S := by
    simpa only [mem_insert,hj.symm,hl.symm,false_or] using hc _ (common_row hk hw hS).2
  have h' : pairs C ⊆ ((A.filter (j ∈ ·)) ×ˢ (B.filter (l ∈ ·))) ∪
      ((A.filter (l ∈ ·)) ×ˢ (B.filter (j ∈ ·))) := by
    intro r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨u,v⟩ := mem_product.mp e
    rcases h _ u with hj|hl
    · exact mem_union_left _ (mk_mem_product (mem_filter.mpr ⟨(mem_inter.mp u).1,hj⟩)
        (mem_filter.mpr ⟨(mem_inter.mp v).2,(h _ v).resolve_left (disjoint_left.mp g hj)⟩))
    · exact mem_union_right _ (mk_mem_product (mem_filter.mpr ⟨(mem_inter.mp u).1,hl⟩)
        (mem_filter.mpr ⟨(mem_inter.mp v).2,(h _ v).resolve_right (disjoint_left.mp g hl)⟩))
  have e := (card_le_card h').trans (card_union_le ..)
  rw [card_product,card_product] at e
  have e' := Nat.cast_le (α := ℝ) |>.mpr e
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at e'
  have ht := hs.ht
  have g (i m : V) := mul_le_mul (hs.deg w y i) (hs.deg w z m)
    (mul_nonneg ht.le (degree_nonneg ..)) (hs.pos ..).le
  have g₁ := g j l
  have g₂ := g l j
  unfold degree at g₁ g₂
  rw [joint_eq,div_le_div_iff₀ (mul_pos (hs.pos ..) (hs.pos ..)) (by positivity)]
  unfold C A B at e'
  linarith only [g₁,g₂,mul_le_mul_of_nonneg_left e' (sq_nonneg t)]

end Weighted
end Furedi.Small
