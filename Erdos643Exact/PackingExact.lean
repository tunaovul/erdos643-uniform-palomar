module

public import Erdos643Exact.ExactShare

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The ground set for the weighted count needs only one point of T. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B T D W : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V} {a : ℝ}

open Local

lemma packing_exact (hk : 2 ≤ k) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ht : T ∈ X.powersetCard (k-1)) :
    let N := X.card - (k-1)
    let W := extSet X F T
    (W.card+1) * (mixed (inside F (X \ T)) W).card + (N-W.card).choose k ≤ (N+1).choose k := by
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have ht' := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨x,hx⟩ := ht'
  let H := inside F (X \ T)
  let W := extSet X F T
  let G := H.image (insert x)
  let Y := insert x (X \ T)
  have hw : W ⊆ Y := (filter_subset ..).trans (subset_insert ..)
  have cy : Y.card = X.card - (k-1) + 1 := by
    rw [show Y = insert x (X \ T) from rfl,card_insert_of_notMem (by simp [hx]),card_sdiff_of_subset st,ct]
  have xw : x ∉ W := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hx
  have xa : ∀ A ∈ H, x ∉ A := fun A ha h => (mem_sdiff.mp ((mem_inside.mp ha).2 h)).2 hx
  have hg : G ⊆ star Y (k+1) x := by
    intro B hb
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu (mem_inside.mp ha).1)
    exact mem_star.mpr ⟨insert_subset (mem_insert_self ..) ((mem_inside.mp ha).2.trans (subset_insert ..)),by rw [card_insert_of_notMem (xa A ha),ca],
      mem_insert_self ..⟩
  have c : (mixed H W).card ≤ (mixed G W).card := by
    apply card_le_card_of_injOn (insert x)
    · intro A ha
      obtain ⟨ha,y,hy⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ ha,y,mem_inter.mpr
        ⟨mem_insert_of_mem (mem_inter.mp hy).1,(mem_inter.mp hy).2⟩⟩
    · intro A ha B hb e
      simpa [xa A (mem_filter.mp ha).1,xa B (mem_filter.mp hb).1] using
        congrArg (fun T : Finset V => T.erase x) e
  have h : ((mixed H W).card : ℝ) ≤ ∑ Z ∈ star Y (k+1-1) x, share W Z := by
    apply (Nat.cast_le.mpr c).trans
    unfold mixed
    rw [← share_count xw hg]
    apply sum_le_sum
    intro Z _
    apply mul_le_of_le_one_left (by unfold share; positivity)
    exact_mod_cast unique_drop (X := X) hf ⟨x,hx⟩ hx Z
  have b := (add_le_add_left (mul_le_mul_of_nonneg_left h
    (by positivity : (0:ℝ) ≤ W.card + (1:ℝ))) _) |>.trans
    (exact_share (by omega : 2 ≤ k+1) hw xw (mem_insert_self ..))
  rw [cy,Nat.add_sub_cancel,Nat.add_sub_cancel] at b
  exact_mod_cast b

end Furedi.Columns
