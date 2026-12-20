module

public import Erdos643Exact.Joint

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sum the bucket bounds and apply Cauchy–Schwarz. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k : ℕ} {P : Finset (V × V)}

def disjointPairs (H : Finset (Finset V)) :=
  (H ×ˢ H).filter fun p => Disjoint p.1 p.2

lemma apart_eq (H : Finset (Finset V)) : apart H = (disjointPairs H).card := by
  simp only [apart,disjointPairs,card_eq_sum_ones,sum_filter,sum_product]

lemma joint_sum (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hp : ∀ z ∈ P, Valid X k F x z) :
    (∑ z ∈ P, apart (red X k F x z)) ≤
      (heavy X k F x 2).card ^ 2 * ((exceptional X k F x).card+2) := by
  let H := heavy X k F x 2
  let r := fun z (p : Finset V × Finset V) => p.1 ∈ red X k F x z ∧ p.2 ∈ red X k F x z
  calc
    _ = ∑ z ∈ P, ((disjointPairs H).bipartiteAbove r z).card := by
      apply sum_congr rfl
      intro z _
      rw [apart_eq]
      congr 1
      ext ⟨T,U⟩
      simp only [disjointPairs,bipartiteAbove,mem_filter,mem_product,r,red,mem_inter,H]
      tauto
    _ = ∑ p ∈ disjointPairs H, (P.bipartiteBelow r p).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ (disjointPairs H).card * ((exceptional X k F x).card+2) := by
      refine sum_le_card_nsmul _ _ _ fun p h => ?_
      obtain ⟨h,hd⟩ := mem_filter.mp h
      exact joint_count hk hn hx hu hf hp (mem_product.mp h).1 hd
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      rw [pow_two,← card_product]
      exact card_filter_le ..

theorem good_upper (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    ∃ e : ℕ, (∑ a ∈ regular X k F x, (good F x a).card) ≤
        (X.card-1)*(k-1)*(2*threshold (outside F x) k) + e ∧
      e^2 ≤ (X.card-1)*(k-1)*(2*((heavy X k F x 2).card^2 * ((exceptional X k F x).card+2))) := by
  obtain ⟨P,hp,cp,hg⟩ := bucket_cover (by omega) hn hx hu hf
  refine ⟨_,hg,?_⟩
  apply le_trans (sq_sum_le_card_mul_sum_sq (s := P) (f := excess (outside F x) k))
  apply Nat.mul_le_mul cp
  apply le_trans _ (Nat.mul_le_mul_left 2 (joint_sum hk hn hx hu hf hp))
  rw [mul_sum]
  exact sum_le_sum fun z hz => bucket_bound hk hn hx hu hf (hp z hz).2.2

end Furedi.Local
