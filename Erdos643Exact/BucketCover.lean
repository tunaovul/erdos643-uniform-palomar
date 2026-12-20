module

public import Erdos643Exact.Buckets

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A collection of at most vp ordered pairs suffices to cover the good pairs. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k : ℕ}

def Valid (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) (z : V × V) :=
  z.1 ∈ regular X k F x ∧ z.2 ∈ X.erase x ∧ z.1 ≠ z.2

lemma bucket_cover (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    ∃ P : Finset (V × V), (∀ z ∈ P, Valid X k F x z) ∧ P.card ≤ (X.card-1)*(k-1) ∧
      (∑ a ∈ regular X k F x, (good F x a).card) ≤
        (X.card-1)*(k-1)*(2*threshold (outside F x) k) + ∑ z ∈ P, excess (outside F x) k z := by
  have h := cover_good hk hn hx hu hf
  let B := fun a => (h a).choose
  have h' : ∀ a, B a ⊆ X.erase x ∧ a ∉ B a ∧ (B a).card ≤ k-1 ∧
      (good F x a).card ≤ ∑ b ∈ B a, (through (outside F x) {a,b}).card :=
    fun a => (h a).choose_spec
  let W := regular X k F x
  let R := fun a => ({a} : Finset V) ×ˢ B a
  let P := W.biUnion R
  have cp : P.card ≤ (X.card-1)*(k-1) := by
    have cw := card_le_card (show W ⊆ X.erase x from regular_sub)
    rw [card_erase_of_mem hx] at cw
    apply le_trans _ (Nat.mul_le_mul_right _ cw)
    refine card_biUnion_le_card_mul _ _ _ fun a _ => ?_
    unfold R
    rw [card_product,card_singleton,one_mul]
    exact (h' a).2.2.1
  refine ⟨P,?_,cp,?_⟩
  · rintro ⟨a,b⟩ hz
    obtain ⟨c,hc,hz⟩ := mem_biUnion.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have e : a = c := mem_singleton.mp ha
    subst c
    exact ⟨hc,(h' a).1 hb,fun (e : a = b) => (h' a).2.1 (e ▸ hb)⟩
  · have hd : (W : Set V).PairwiseDisjoint R := by
      intro a _ b _ ne
      exact disjoint_left.mpr fun z ha hb =>
        ne ((mem_singleton.mp (mem_product.mp ha).1).symm.trans
          (mem_singleton.mp (mem_product.mp hb).1))
    let f := fun z : V × V => (through (outside F x) {z.1,z.2}).card
    have h₁ : (∑ a ∈ W, (good F x a).card) ≤ ∑ z ∈ P, f z := by
      rw [show P = W.biUnion R from rfl,sum_biUnion hd]
      apply sum_le_sum
      intro a _
      simpa [R,f,sum_product] using (h' a).2.2.2
    apply h₁.trans
    calc
      _ ≤ ∑ z ∈ P, (2*threshold (outside F x) k + excess (outside F x) k z) := by
        refine sum_le_sum fun z _ => ?_
        unfold f excess
        omega
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ cp) _

end Furedi.Local
