module

public import Erdos643Exact.PairRemainder

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cost of two exceptional triples. -/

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

set_option maxHeartbeats 800000 in
lemma pair_two (hs : Valid X 4 F W a t) (hr : 0 ≤ r) (hp : PairValid X F W r)
    (hi : Meeting (common X 4 F y z)) (hw : w ∈ X)
    (hj : Cover (common X 4 F y z) w j) (hl : Cover (common X 4 F y z) w l)
    (hne : j ≠ l) (he : 2 ≤ (outside (common X 4 F y z) w).card) :
    joint X 4 F W w y z ≤ 2*r+4/(t*a) := by
  let A := col X 4 F w y
  let B := col X 4 F w z
  let K := A ∩ B
  let G := K.filter fun T => (T ∩ {j,l}).Nonempty
  let L := K.filter fun T => ¬ (T ∩ {j,l}).Nonempty
  have lc : L.card ≤ 1 := pair_remainder hi hw hj hl hne he
  have g : pairs K ⊆ pairs G ∪ ((G ×ˢ L) ∪ (L ×ˢ G)) := by
    intro p h
    obtain ⟨h,d⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_product.mp h
    have split (T : Finset V) (ht : T ∈ K) : T ∈ G ∨ T ∈ L := by
      simp only [G,L,mem_filter,ht,true_and,em]
    rcases split _ u with h₁|h₁ <;> rcases split _ v with h₂|h₂
    · exact mem_union_left _ (mem_filter.mpr ⟨mk_mem_product h₁ h₂,d⟩)
    · exact mem_union_right _ (mem_union_left _ (mk_mem_product h₁ h₂))
    · exact mem_union_right _ (mem_union_right _ (mk_mem_product h₁ h₂))
    have e := card_le_one.mp lc _ h₁ _ h₂
    rw [← e,disjoint_self] at d
    have c := (mem_powersetCard.mp (mem_filter.mp (mem_inter.mp u).1).1).2
    simp [d] at c
  have b := ((card_le_card g).trans (card_union_le ..)).trans
    (Nat.add_le_add_left (card_union_le ..) _)
  rw [card_product,card_product] at b
  have e : (pairs K).card ≤ (pairs G).card+2*G.card := by
    rcases show L.card = 0 ∨ L.card = 1 by omega with h|h <;> rw [h] at b <;> omega
  have e' := Nat.cast_le (α := ℝ) |>.mpr e
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e'
  have h : G ⊆ A.filter (j ∈ ·) ∪ A.filter (l ∈ ·) := by
    intro T ht
    obtain ⟨ht,p,hp⟩ := mem_filter.mp ht
    obtain ⟨pt,hp⟩ := mem_inter.mp hp
    simp only [mem_insert,mem_singleton] at hp
    have ta : T ∈ A := (mem_inter.mp ht).1
    simp only [mem_union,mem_filter,ta,true_and]
    exact hp.elim (fun e => Or.inl (e ▸ pt)) (fun e => Or.inr (e ▸ pt))
  have h' : (G.card:ℝ) ≤ degree A j + degree A l := by
    unfold degree
    exact_mod_cast (card_le_card h).trans (card_union_le ..)
  have h₁ := meet_product (w := w) (y := y) (z := z) hs hr hp
    (show G ⊆ K from filter_subset ..) (T := {j,l}) fun _ h => (mem_filter.mp h).2
  simp [offDiag_card,hne] at h₁
  have h₂ : t*(G.card:ℝ) ≤ 2*W w y := by
    unfold A at h'
    linarith only [mul_le_mul_of_nonneg_left h' hs.ht.le,hs.deg w y j,hs.deg w y l]
  have h₃ := mul_le_mul h₂ (hs.base w z) hs.ha.le (by have := hs.pos w y; positivity)
  rw [joint_eq,div_le_iff₀ (mul_pos (hs.pos ..) (hs.pos ..)),add_mul,div_mul_eq_mul_div]
  apply e'.trans
  apply add_le_add (by simpa [mul_assoc] using h₁)
  rw [le_div_iff₀ (mul_pos hs.ht hs.ha)]
  linarith only [h₃]

end Weighted
end Furedi.Small
