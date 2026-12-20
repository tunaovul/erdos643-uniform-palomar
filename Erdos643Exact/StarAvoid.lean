module

public import Erdos643Exact.LinkCoverCount

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The extension set of an outside triple forces missing traces
that avoid the triple. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

def forced (v d : ℕ) : ℕ :=
  (v-3).choose 3 - (v-3-d).choose 3 -
    ((v-2).choose 3 - (v-3-d).choose 3)/(d+1)

lemma force_sub (hx : x ∈ X) (_hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (ht : T ∈ (X.erase x).powersetCard 3)
    (hw : W ⊆ extSet (X.erase x) (outside F x) T) :
    forced (X.card-1) W.card ≤
      ((missing X 4 F x).filter fun A => Disjoint T A ∧ (A ∩ W).Nonempty).card := by
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have sx := st.trans (erase_subset ..)
  have xt := (subset_erase.mp st).2
  let Y := X \ T
  let K := star Y 4 x
  let P := (K.filter (· ∈ F))
  have sw : W ⊆ extSet X F T := by
    intro a ha
    obtain ⟨hs,he⟩ := mem_filter.mp (hw ha)
    exact mem_filter.mpr ⟨sdiff_subset_sdiff (erase_subset ..) (Subset.refl T) hs,
      (mem_outside.mp he).1⟩
  have hy : x ∈ Y := mem_sdiff.mpr ⟨hx,xt⟩
  have wy : W ⊆ Y := sw.trans (filter_subset ..)
  have xw : x ∉ W := fun h => notMem_erase x X (mem_sdiff.mp (mem_filter.mp (hw h)).1).1
  have he : UniqueExt P W := by
    intro A ha B hb a ha' b hb' e
    exact trace_unique (X := X) hf (card_pos.mp (by omega : 0 < T.card))
      (mem_inside.mpr ⟨(mem_filter.mp ha).2,(mem_star.mp (mem_filter.mp ha).1).1⟩)
      (mem_inside.mpr ⟨(mem_filter.mp hb).2,(mem_star.mp (mem_filter.mp hb).1).1⟩)
      (inter_subset_inter (Subset.refl _) sw ha') (inter_subset_inter (Subset.refl _) sw hb') e
  have p : ((mixed P W).card:ℝ) ≤ ∑ Z ∈ star Y (4-1) x, share W Z := by
    unfold mixed
    rw [← share_count xw (show P ⊆ star Y 4 x from filter_subset ..)]
    apply sum_le_sum
    intro Z _
    apply mul_le_of_le_one_left (by unfold share; positivity)
    exact_mod_cast he.drops_one (Subset.refl _) Z
  let v := X.card-1
  have hv : 3 ≤ v := by
    have := card_le_card st
    rw [card_erase_of_mem hx] at this
    omega
  have cy : Y.card = v-2 := by unfold Y; rw [card_sdiff_of_subset sx,ct]; omega
  have h : (mixed P W).card ≤ ((v-2).choose 3-(v-3-W.card).choose 3)/(W.card+1) := by
    have a := exact_share (by decide : 2 ≤ 4) wy xw hy
    rw [cy,show v-2-1=v-3 by omega] at a
    have b : (W.card+1)*(mixed P W).card + (v-3-W.card).choose 3 ≤ (v-2).choose 3 := by
      exact_mod_cast (add_le_add_left
        (mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ W.card+1)) _).trans a
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [mul_comm]
    omega
  have tk := card_filter_add_card_filter_not (s := K) (fun A => (A ∩ W).Nonempty)
  have eq : K.filter (fun A => ¬ (A ∩ W).Nonempty) = star (Y \ W) 4 x := by
    ext A
    simp only [K,mem_filter,mem_star,subset_sdiff,disjoint_iff_inter_eq_empty,
      not_nonempty_iff_eq_empty]
    tauto
  rw [eq,card_star (mem_sdiff.mpr ⟨hy,xw⟩) (by decide),card_sdiff_of_subset wy,
    Nat.sub_right_comm,show K = star Y 4 x from rfl,card_star hy (by decide),cy,
    show v-2-1=v-3 by omega] at tk
  have g := card_filter_add_card_filter_not (s := mixed K W) (· ∈ F)
  have eg : (mixed K W).filter (· ∈ F) = mixed P W := by
    ext; simp [P,mixed,and_comm,and_left_comm]
  rw [eg] at g
  apply le_trans _ (card_le_card (s := (mixed K W).filter (· ∉ F)) ?_)
  · change forced v W.card ≤ _
    change (mixed K W).card + (v-3-W.card).choose 3 = (v-3).choose 3 at tk
    unfold forced
    omega
  intro A ha
  obtain ⟨ha,af⟩ := mem_filter.mp ha
  obtain ⟨ha,ag⟩ := mem_filter.mp ha
  obtain ⟨sa,ca,xa⟩ := mem_star.mp ha
  exact mem_filter.mpr ⟨mem_missing.mpr ⟨mem_star.mpr ⟨sa.trans sdiff_subset,ca,xa⟩,af⟩,
    (subset_sdiff.mp sa).2.symm,ag⟩

end Four
end Furedi.Small
