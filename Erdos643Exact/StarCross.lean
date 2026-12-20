module

public import Erdos643Exact.SixBase

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Disjoint pairs between a star and its exterior, counted by their unions. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

def atPoint (F : Finset (Finset V)) (x : V) := F.filter (x ∈ ·)

lemma cross_count (hk : 1 ≤ k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    (∑ A ∈ outside F x, ((atPoint F x).filter (Disjoint A)).card) ≤
      (X.card-1).choose (2*k-1) := by
  let H := outside F x
  let U := star X (2*k) x
  calc
    _ ≤ ∑ A ∈ H, (U.bipartiteAbove (splits F) A).card := by
      refine sum_le_sum fun A ha => card_le_card_of_injOn (A ∪ ·) ?_ ?_
      · intro B hb
        obtain ⟨hb,hd⟩ := mem_filter.mp hb
        obtain ⟨fb,xb⟩ := mem_filter.mp hb
        obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu (mem_outside.mp ha).1)
        obtain ⟨sb,cb⟩ := mem_powersetCard.mp (hu fb)
        refine mem_filter.mpr ⟨mem_star.mpr ⟨union_subset sa sb,?_,mem_union_right _ xb⟩,
          subset_union_left,?_⟩
        · rw [card_union_of_disjoint hd,ca,cb,two_mul]
        · change (A ∪ B) \ A ∈ F
          rwa [union_comm,union_sdiff_cancel_right hd.symm]
      · intro B hb C hc e
        exact partner_eq (mem_filter.mp hb).2 (mem_filter.mp hc).2 e
    _ = ∑ W ∈ U, (H.bipartiteBelow (splits F) W).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _W ∈ U, 1 := by
      apply sum_le_sum
      intro W hw
      have xw := (mem_star.mp hw).2.2
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha,sa⟩ := mem_filter.mp ha
      obtain ⟨hb,sb⟩ := mem_filter.mp hb
      obtain ⟨fa,xa⟩ := mem_outside.mp ha
      obtain ⟨fb,xb⟩ := mem_outside.mp hb
      exact (hf.split_unique fa fb sa sb).resolve_right fun he =>
        xa (he.symm ▸ mem_sdiff.mpr ⟨xw,xb⟩)
    _ = _ := by simp [U,card_star hx (by omega : 1 ≤ 2*k)]

lemma cross_lower (hk : 1 ≤ k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    ((outside F x).card:ℝ)*degree F x ≤ P X.card k * Spectral.D X.card k +
      ∑ i ∈ X.erase x, degree (atPoint F x) i * degree (outside F x) i := by
  let G := atPoint F x
  let H := outside F x
  have h : (∑ _A ∈ H, degree F x) ≤
      ∑ A ∈ H, (((G.filter (Disjoint A)).card:ℝ) + pointSum (degree G) A) := by
    refine sum_le_sum fun A _ => ?_
    rw [pointSum,← sum_inter_card,card_eq_sum_ones (s := G.filter _),sum_filter]
    push_cast
    change (G.card:ℝ) ≤ _
    rw [show (G.card:ℝ) = ∑ _ ∈ G, (1:ℝ) by simp,← sum_add_distrib]
    refine sum_le_sum fun B _ => ?_
    split
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rename_i h'
    rw [zero_add]
    exact_mod_cast card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h')
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum,sum_pointSum (outside_sub hu)] at h
  rw [P_mul hk]
  exact h.trans (add_le_add (Nat.cast_le.mpr (cross_count hk hx hu hf)) le_rfl)

end Furedi.Small
