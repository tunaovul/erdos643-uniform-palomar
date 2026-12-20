module

public import Erdos643Exact.CoverPair

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An ordered pair of common completions with singleton intersection
can be recorded at only one point. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}


def records (H : Finset (Finset V)) (w : V) :=
  (H ×ˢ H).filter fun r => r.1 ∩ r.2 = {w}

lemma record_bound (hk : 4 ≤ k) (hw : w ∈ X) :
    (pairs (col X k F w y ∩ col X k F w z)).card ≤
      (records (common X k F y z) w).card := by
  let C := col X k F w y ∩ col X k F w z
  have ne (r : Rows V) (hr : r ∈ pairs C) : w ∉ r.1 ∧ w ∉ r.2 := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hr).1
    exact ⟨(common_row hk hw a).1,(common_row hk hw b).1⟩
  apply card_le_card_of_injOn (fun r => (insert w r.1,insert w r.2))
  · rintro ⟨A,B⟩ hr
    obtain ⟨h,d⟩ := mem_filter.mp hr
    obtain ⟨a,b⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mk_mem_product (common_row hk hw a).2 (common_row hk hw b).2,?_⟩
    change insert w A ∩ insert w B = {w}
    ext u
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => by
      by_contra hn
      exact disjoint_left.mp d (h.1.resolve_left hn) (h.2.resolve_left hn),fun h => ⟨Or.inl h,Or.inl h⟩⟩
  · intro a ha b hb he
    simpa [(ne a ha).1,(ne a ha).2,(ne b hb).1,(ne b hb).2] using
      congrArg (fun t : Rows V => (t.1.erase w,t.2.erase w)) he

lemma record_sum {E : Finset (Rows V)}
    (he : ∀ w ∈ U, records H w ⊆ E) :
    ∑ w ∈ U, (records H w).card ≤ E.card := by
  have h : ∀ w ∈ U, E.filter (fun r => r.1 ∩ r.2 = {w}) ∩ (H ×ˢ H) = records H w := by
    intro w hw
    ext r
    simp only [mem_inter,mem_filter,records]
    exact ⟨fun g => ⟨g.2,g.1.2⟩,fun g => ⟨⟨he w hw (mem_filter.mpr g),g.2⟩,g.1⟩⟩
  apply le_trans (b := ∑ w ∈ U, (E.filter (fun r => r.1 ∩ r.2 = {w})).card)
    (sum_le_sum (fun w hw => by rw [← h w hw]; exact card_le_card inter_subset_left))
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_one.mpr
  intro a ha b hb
  exact singleton_inj.mp ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

lemma joint_sum_bound (hk : 4 ≤ k) (hs : 0 < s) (hU : U ⊆ X)
    {E : Finset (Rows V)} (he : ∀ w ∈ U, records (common X k F y z) w ⊆ E) :
    (∑ w ∈ U, joint X k F s w y z) ≤ (E.card:ℝ)/(0.4*s)^2 := by
  have hg := record_sum he
  apply le_trans (b := ∑ w ∈ U, ((records (common X k F y z) w).card:ℝ)/(0.4*s)^2)
  · apply sum_le_sum
    intro w hw
    rw [joint_eq,sq]
    apply div_le_div₀ (by positivity) (Nat.cast_le.mpr (record_bound hk (hU hw))) (by positivity)
    exact mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity) (denom_pos hs _).le
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hg) (sq_nonneg _)

lemma joint_out {A : Finset V} (hs : 0 < s) (hc : A.card ≤ k) :
    (∑ w ∈ X, joint X n F s w y z) ≤ k + ∑ w ∈ X \ A, joint X n F s w y z := by
  have h := sum_le_card_nsmul (X ∩ A) _ 1 fun w _ => joint_one hs X n F w y z
  rw [nsmul_eq_mul,mul_one] at h
  have e := sum_inter_add_sum_sdiff X A (fun w => joint X n F s w y z)
  exact e.ge.trans (add_le_add (h.trans (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hc))) le_rfl)

end Furedi.Small
