module

public import Erdos643Exact.CoverTrim

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cost at one endpoint of an isolated cover. -/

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

lemma end_cost (hk : 4 ≤ k) (hs : Valid X k F W a t) (hw : w ∈ X) (hne : w ≠ i)
    {D : ℕ} (dd : (outside (common X k F y z) i).card ≤ D) :
    joint X k F W w y z ≤ 2*D/(t*a) + (D:ℝ)^2/a^2 := by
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
  have h : pairs C ⊆ (L ×ˢ (B.filter (i ∈ ·))) ∪ ((A.filter (i ∈ ·)) ×ˢ L) ∪ (L ×ˢ L) := by
    intro r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨u,v⟩ := mem_product.mp e
    by_cases hh : i ∈ r.1
    · exact mem_union_left _ <| mem_union_right _ (mk_mem_product (mem_filter.mpr ⟨(mem_inter.mp u).1,hh⟩)
        (mem_outside.mpr ⟨v,disjoint_left.mp g hh⟩))
    by_cases h' : i ∈ r.2
    · exact mem_union_left _ (mem_union_left _ (mk_mem_product (mem_outside.mpr ⟨u,hh⟩)
        (mem_filter.mpr ⟨(mem_inter.mp v).2,h'⟩)))
    exact mem_union_right _ (mk_mem_product (mem_outside.mpr ⟨u,hh⟩) (mem_outside.mpr ⟨v,h'⟩))
  have he := ((card_le_card h).trans (card_union_le ..)).trans
    (Nat.add_le_add_right (card_union_le ..) _)
  rw [card_product,card_product,card_product] at he
  have he' := Nat.cast_le (α := ℝ) |>.mpr he
  simp only [Nat.cast_add,Nat.cast_mul] at he'
  have dl : (L.card:ℝ) ≤ D :=
    Nat.cast_le.mpr (hd.trans ((card_le_card (filter_subset ..)).trans dd))
  have ha := hs.ha
  have ht := hs.ht
  have hp := mul_pos (hs.pos w y) (hs.pos w z)
  rw [joint_eq]
  apply le_trans (div_le_div_of_nonneg_right he' hp.le)
  rw [add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ hp (by positivity)]
    have g₁ := mul_le_mul (hs.deg w y i) (hs.base w z) ha.le (hs.pos ..).le
    have g₂ := mul_le_mul (hs.deg w z i) (hs.base w y) ha.le (hs.pos ..).le
    unfold degree at g₁ g₂
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left g₁ (Nat.cast_nonneg (α := ℝ) L.card),
      mul_le_mul_of_nonneg_left g₂ (Nat.cast_nonneg (α := ℝ) L.card),
      mul_le_mul_of_nonneg_right dl hp.le]
  · rw [sq,sq]
    exact div_le_div₀ (by positivity) (mul_self_le_mul_self (by positivity) dl)
      (by positivity) (mul_le_mul (hs.base ..) (hs.base ..) ha.le (hs.pos ..).le)

end Weighted
end Furedi.Small
