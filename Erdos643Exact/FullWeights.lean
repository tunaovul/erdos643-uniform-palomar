module

public import Erdos643Exact.Boundary

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The full sum of the T_s in §7. Fix one edge and count the choices of
the other edge and their common union, allowing equal edges. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi
variable {V : Type*} [DecidableEq V] {X A : Finset V} {s n k v : ℕ}

private lemma count_both {α β : Type*} (H : Finset α) (U : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    (∑ A ∈ H, (U.filter (r A)).card) =
      ∑ W ∈ U, (H.filter (fun A => r A W)).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

lemma full_weight_sum (hk : 1 ≤ k) (hn : 2*k ≤ X.card) (ha : A ∈ X.powersetCard k) :
    (∑ T ∈ X.powersetCard k, weight (X.card+1-2*k) (A ∩ T).card) =
      (X.card-k).choose (k-1) * (2*k-1).choose k := by
  let U := through (X.powersetCard (2*k-1)) A
  have h : ∀ T ∈ X.powersetCard k, weight (X.card+1-2*k) (A ∩ T).card =
      (U.filter (T ⊆ ·)).card := by
    intro T ht
    rw [← common_unions hn hk ha ht]
    unfold U through
    rw [filter_filter]
  rw [sum_congr rfl h, count_both (X.powersetCard k) U (· ⊆ ·)]
  have cu : U.card = (X.card-k).choose (k-1) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    unfold U
    rw [through, card_filter_powersetCard_subset _ _ _ hs (by omega),
      hc, show 2*k-1-k = k-1 by omega]
  calc
    _ = ∑ _W ∈ U, (2*k-1).choose k := by
      refine sum_congr rfl fun W hw => ?_
      obtain ⟨sw,cw⟩ := mem_powersetCard.mp (mem_through.mp hw).1
      have e : ((X.powersetCard k).filter (· ⊆ W)) = W.powersetCard k := by
        ext T
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sw,h.2⟩,h.1⟩⟩
      rw [e, card_powersetCard, cw]
    _ = _ := by rw [sum_const, cu, smul_eq_mul]

lemma full_inter_sum (ha : A ∈ X.powersetCard k) (hs : s ≤ k) :
    (∑ T ∈ X.powersetCard k, (A ∩ T).card.choose s) =
      k.choose s * (X.card-s).choose (k-s) := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  have h : ∀ T : Finset V, (A ∩ T).card.choose s = ((A.powersetCard s).filter (· ⊆ T)).card := by
    intro T
    rw [← card_powersetCard]
    congr 1
    ext I
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  simp_rw [h]
  rw [count_both (X.powersetCard k) (A.powersetCard s) (fun T I => I ⊆ T)]
  calc
    _ = ∑ _I ∈ A.powersetCard s, (X.card-s).choose (k-s) := by
      refine sum_congr rfl fun I hi => ?_
      obtain ⟨si,ci⟩ := mem_powersetCard.mp hi
      rw [card_filter_powersetCard_subset _ _ _ (si.trans sa) (by omega), ci]
    _ = _ := by rw [sum_const, card_powersetCard, ca, smul_eq_mul]

lemma full_identity (hk : 1 ≤ k) (hv : 2*k ≤ v) :
    ∑ j ∈ range k, (v+1-2*k-1).choose j * (k.choose (j+1) *
      (v-(j+1)).choose (k-(j+1))) = (v-k).choose (k-1) * (2*k-1).choose k := by
  let X := range v
  have cx : X.card = v := card_range v
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq (show k ≤ X.card by omega)
  have ha := mem_powersetCard.mpr ⟨sa,ca⟩
  have hw := full_weight_sum hk (by omega) ha
  rw [cx] at hw
  rw [← hw]
  have p : ∀ T ∈ X.powersetCard k, weight (v+1-2*k) (A ∩ T).card =
      ∑ j ∈ range k, (v+1-2*k-1).choose j * (A ∩ T).card.choose (j+1) :=
    fun T _ => weight_sum (by omega) ((card_le_card inter_subset_left).trans_eq ca)
  rw [sum_congr rfl p, sum_comm (s := X.powersetCard k)]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, full_inter_sum ha (mem_range.mp hj), cx]

namespace Spectral

/-- The index j denotes s−1. -/
def term (v k c j : ℕ) : ℝ :=
  (c-1).choose j * ((k.choose (j+1) : ℝ)^2 / v.choose (j+1))

lemma sum_term (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) :
    K n k * (∑ j ∈ range k, term (n-1) k (n-2*k) j) = D n k * J k := by
  have h := full_identity hk (show 2*k ≤ n-1 by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  rw [K, D, J, ← Nat.cast_mul, ← h, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hs : j+1 ≤ k := mem_range.mp hj
  have hp : (0 : ℝ) < (n-1).choose (j+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have he := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_mul (n := n-1) hs)
  rw [Nat.cast_mul,Nat.cast_mul] at he
  rw [term,Nat.cast_mul,Nat.cast_mul]
  field_simp
  linarith only [congrArg (fun t : ℝ => t * (n-2*k-1).choose j * k.choose (j+1)) he]

end Spectral
end Furedi
