module

public import Erdos643Exact.BandsSecond

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Graph weights can use a product bound at distinct points. This
allows the point x to have a larger degree than the other points. -/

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

variable {r : ℝ} {K G : Finset (Finset V)}

def PairValid (X : Finset V) (F : Finset (Finset V)) (W : V → V → ℝ) (r : ℝ) : Prop :=
  ∀ w y i j, i ≠ j →
    degree (col X 4 F w y) i * degree (col X 4 F w y) j ≤ r * W w y ^ 2

lemma common_product (hv : Valid X 4 F W a t) (hr : 0 ≤ r) (hp : PairValid X F W r)
    (h : K ⊆ col X 4 F w y ∩ col X 4 F w z) (he : i ≠ j) :
    degree K i * degree K j ≤ r * (W w y * W w z) := by
  have g (b : V) (h : K ⊆ col X 4 F w b) :
      degree K i * degree K j ≤ r * W w b ^ 2 :=
    le_trans (mul_le_mul (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h)))
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h)))
      (degree_nonneg K j) (degree_nonneg ..)) (hp w b i j he)
  rcases le_total (W w y) (W w z) with e|e
  · exact (g y (h.trans inter_subset_left)).trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_left e (hv.pos ..).le) hr)
  exact (g z (h.trans inter_subset_right)).trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_mul_of_nonneg_right e (hv.pos ..).le) hr)

lemma meet_product (hv : Valid X 4 F W a t) (hr : 0 ≤ r) (hp : PairValid X F W r)
    (h : K ⊆ col X 4 F w y ∩ col X 4 F w z)
    (he : ∀ A ∈ K, (A ∩ T).Nonempty) :
    ((pairs K).card:ℝ) ≤ (T.offDiag.card:ℝ) * (r * (W w y * W w z)) := by
  let B := fun p : V × V => (K.filter (p.1 ∈ ·)) ×ˢ (K.filter (p.2 ∈ ·))
  have sub : pairs K ⊆ T.offDiag.biUnion B := by
    rintro ⟨A,D⟩ h
    obtain ⟨h,hd⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨i,hi⟩ := he _ ha
    obtain ⟨j,hj⟩ := he _ hb
    obtain ⟨ia,it⟩ := mem_inter.mp hi
    obtain ⟨jb,jt⟩ := mem_inter.mp hj
    have ne : i ≠ j := by rintro rfl; exact disjoint_left.mp hd ia jb
    exact mem_biUnion.mpr ⟨(i,j),mem_offDiag.mpr ⟨it,jt,ne⟩,
      mk_mem_product (mem_filter.mpr ⟨ha,ia⟩) (mem_filter.mpr ⟨hb,jb⟩)⟩
  have e := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at e
  apply e.trans
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p h' => ?_
  rw [show B p = _ ×ˢ _ from rfl,card_product,Nat.cast_mul]
  exact common_product hv hr hp h (mem_offDiag.mp h').2.2

end Weighted
end Furedi.Small
