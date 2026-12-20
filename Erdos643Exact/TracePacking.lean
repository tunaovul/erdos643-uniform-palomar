module

public import Erdos643Exact.SelectTrace

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting edges avoiding a trace but meeting its extension set.
Adding one point of the trace lets us use the existing star count. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B T D W : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V} {a : ℝ}

open Local

def extSet (X : Finset V) (F : Finset (Finset V)) (T : Finset V) :=
  (X \ T).filter fun x => insert x T ∈ F

lemma ext_card (hk : 1 ≤ k) (hu : F ⊆ X.powersetCard k)
    (ht : T ∈ X.powersetCard (k-1)) :
    (extSet X F T).card = (through F T).card := by
  have ct := (mem_powersetCard.mp ht).2
  apply card_bij (fun x _ => insert x T)
  · exact fun x hx => mem_through.mpr ⟨(mem_filter.mp hx).2,subset_insert ..⟩
  · intro x hx y _ e
    exact (mem_insert.mp (show x ∈ insert y T by rw [← e]; simp)).resolve_right
      (mem_sdiff.mp (mem_filter.mp hx).1).2
  · intro A ha
    obtain ⟨ha,ta⟩ := mem_through.mp ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu ha)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ T).card by rw [card_sdiff_of_subset ta]; omega)
    obtain ⟨xa,xt⟩ := mem_sdiff.mp hx
    have e := eq_of_subset_of_card_le (insert_subset xa ta)
      (show A.card ≤ (insert x T).card by rw [card_insert_of_notMem xt]; omega)
    exact ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨sa xa,xt⟩,by rwa [e]⟩,e⟩

lemma unique_drop (hf : Admissible F) (ht : T.Nonempty) (hx : x ∈ T) (Z : Finset V) :
    (((inside F (X \ T)).image (insert x)).bipartiteBelow (drops (extSet X F T)) Z).card ≤ 1 := by
  have h : ∀ A ∈ (inside F (X \ T)).image (insert x), drops (extSet X F T) A Z →
      ∃ y, A = insert y Z ∧ y ∉ T ∧ y ∉ Z ∧ insert y T ∈ F ∧
        Disjoint T (Z.erase x) ∧ insert y (Z.erase x) ∈ F := by
    intro A ha hd
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb,sb⟩ := mem_inside.mp hb
    obtain ⟨y,hy,rfl⟩ := hd
    obtain ⟨ya,yw⟩ := mem_inter.mp hy
    obtain ⟨yw,ft⟩ := mem_filter.mp yw
    have yt := (mem_sdiff.mp yw).2
    have ne : y ≠ x := by rintro rfl; contradiction
    have xb : x ∉ B := fun b => (mem_sdiff.mp (sb b)).2 hx
    have e : ((insert x B).erase y).erase x = B.erase y := by
      rw [erase_right_comm,erase_insert xb]
    refine ⟨y,(insert_erase ya).symm,yt,notMem_erase _ _,ft,?_⟩
    rw [e,insert_erase ((mem_insert.mp ya).resolve_left ne)]
    exact ⟨disjoint_left.mpr fun i it ib => (mem_sdiff.mp (sb (mem_of_mem_erase ib))).2 it,hb⟩
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨y,rfl,yt,yz,fy,d,gy⟩ := h A (mem_filter.mp ha).1 (mem_filter.mp ha).2
  obtain ⟨z,rfl,zt,zz,fz,_,gz⟩ := h B (mem_filter.mp hb).1 (mem_filter.mp hb).2
  suffices y = z by rw [this]
  by_contra ne
  exact hf.common_completions ht (singleton_nonempty y) d (W := {z})
    (by simp [yt,yz]) (by simp [zt,zz]) (by simpa) (by simpa) (by simpa) (by simpa) (by simp [ne])

lemma trace_packing (hk : 2 ≤ k) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ht : T ∈ X.powersetCard (k-1)) :
    ((extSet X F T).card-k) * (mixed (inside F (X \ T)) (extSet X F T)).card ≤ X.card.choose k := by
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have ht' := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨x,hx⟩ := ht'
  let H := inside F (X \ T)
  let W := extSet X F T
  let G := H.image (insert x)
  have hw : W ⊆ X := (filter_subset ..).trans sdiff_subset
  have xw : x ∉ W := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hx
  have xa : ∀ A ∈ H, x ∉ A := fun A ha h => (mem_sdiff.mp ((mem_inside.mp ha).2 h)).2 hx
  have hg : G ⊆ star X (k+1) x := by
    intro B hb
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu (mem_inside.mp ha).1)
    exact mem_star.mpr ⟨insert_subset (st hx) sa,by rw [card_insert_of_notMem (xa A ha),ca],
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
  have h : ((mixed H W).card : ℝ) ≤ ∑ Z ∈ star X (k+1-1) x, share W Z := by
    apply (Nat.cast_le.mpr c).trans
    unfold mixed
    rw [← share_count xw hg]
    apply sum_le_sum
    intro Z _
    apply mul_le_of_le_one_left (by unfold share; positivity)
    exact_mod_cast unique_drop (X := X) hf ⟨x,hx⟩ hx Z
  have b := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (W.card-(k+1-1)))).trans
    (share_bound (by omega : 1 ≤ k+1) hw xw (st hx))
  rw [Nat.add_sub_cancel] at b
  exact le_trans (by exact_mod_cast b : (W.card-k)*(mixed H W).card ≤ (X.card-1).choose k)
    (Nat.choose_le_choose _ (Nat.sub_le ..))

end Furedi.Columns
