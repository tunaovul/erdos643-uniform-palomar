module

public import Erdos643Exact.UnionEndpoints

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Count marked subsets of missing edges to control many exceptional points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local
variable {r : ℕ}

lemma mark_heavy (hx : x ∈ X) (hs : U ⊆ exceptional X k F x) (er : 0 < r) (hr : r ≤ k-1)
    (hk : 1 ≤ k) :
    U.card * weight (X.card-2*k) (k-1) ≤ 2 * ((r-1)*(missing X k F x).card +
      U.card.choose r * (X.card-1-r).choose (k-1-r)) := by
  let H := missing X k F x
  have h₁ : U.card * weight (X.card-2*k) (k-1) ≤ 2 * (∑ A ∈ H, (U ∩ A).card) := by
    rw [← hits,mul_sum]
    apply le_trans (b := ∑ _a ∈ U, weight (X.card-2*k) (k-1)) (by simp)
    apply sum_le_sum
    intro a ha
    have hw := (mem_filter.mp (mem_filter.mp (hs ha)).2).2
    simpa [through,deg,H] using hw
  have inc (A : Finset V) (_ha : A ∈ H) :
      (U ∩ A).card ≤ (r-1) + ((U.powersetCard r).filter (· ⊆ A)).card := by
    have eq : (U.powersetCard r).filter (· ⊆ A) = (U ∩ A).powersetCard r := by
      ext; simp only [mem_filter,mem_powersetCard,subset_inter_iff]; tauto
    rw [eq,card_powersetCard]
    generalize (U ∩ A).card = d
    cases r with
    | zero => omega
    | succ r =>
      induction d with
      | zero => omega
      | succ d ih =>
        rcases le_or_gt r d with h|h
        · have := Nat.choose_pos h
          rw [Nat.choose_succ_succ,Nat.succ_eq_add_one r]
          omega
        omega
  apply h₁.trans
  apply Nat.mul_le_mul_left
  apply (sum_le_sum inc).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm H.card]
  apply Nat.add_le_add_left
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter,← card_eq_sum_ones]
  rw [← card_powersetCard (s := U)]
  apply sum_le_card_nsmul
  intro T ht
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have ss := st.trans (hs.trans exceptional_sub)
  have xt := fun h : x ∈ T => notMem_erase x X (ss h)
  have g := insert_subset hx (ss.trans (erase_subset ..))
  have cg : (insert x T).card = r+1 := by rw [card_insert_of_notMem xt,ct]
  rw [show X.card-1-r=X.card-(insert x T).card by omega,
    show k-1-r=k-(insert x T).card by omega,← card_filter_powersetCard_subset _ _ _ g (by omega)]
  apply card_le_card
  intro A ha
  obtain ⟨ma,ta⟩ := mem_filter.mp ha
  obtain ⟨sa,ca,xa⟩ := mem_star.mp (mem_missing.mp ma).1
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sa,ca⟩,insert_subset xa ta⟩

end Furedi.Small
