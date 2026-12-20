module

public import Erdos643Exact.ShortPairs

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Taking complements within a fixed union preserves intersection size. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

def partnerIn (x : V) (H : Finset (Finset V)) (A W : Finset V) :=
  A ⊆ insert x W ∧ insert x W \ A ∈ H

instance (x : V) (H : Finset (Finset V)) (A W : Finset V) :
    Decidable (partnerIn x H A W) := by unfold partnerIn; infer_instance

lemma flip_eq (ha : A ⊆ W) : W \ (W \ A) = A := by
  ext i
  simp only [mem_sdiff]
  exact ⟨fun h => by_contra fun g => h.2 ⟨h.1,g⟩,fun h => ⟨ha h,fun e => e.2 h⟩⟩

lemma flip_card (ha : A ⊆ W) (hb : B ⊆ W) (hw : W.card = 2*k)
    (ca : A.card = k) (cb : B.card = k) :
    ((W \ A) ∩ (W \ B)).card = (A ∩ B).card := by
  have e : (W \ A) ∩ (W \ B) = W \ (A ∪ B) := by
    ext i; simp only [mem_sdiff,mem_inter,mem_union]; tauto
  rw [e,card_sdiff_of_subset (union_subset ha hb)]
  have := card_union_add_card_inter A B
  omega

lemma narrow_dual (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hw : W ∈ (X.erase x).powersetCard (2*k-1)) (hk : 1 ≤ k) (r : ℕ) :
    (narrow (inside (outside F x) W) r).card ≤
      2*((inside (outside F x) W).card-1) +
      (narrow ((missing X k F x).filter (fun M => partnerIn x (outside F x) M W)) r).card := by
  obtain ⟨sw,cw⟩ := mem_powersetCard.mp hw
  obtain ⟨sw,nw⟩ := subset_erase.mp sw
  let Z := insert x W
  let I := inside (outside F x) W
  have cz : Z.card = 2*k := by unfold Z; rw [card_insert_of_notMem nw,cw]; omega
  have az {A} (ha : A ∈ I) : A ⊆ Z := (mem_inside.mp ha).2.trans (subset_insert ..)
  have ca {A} (ha : A ∈ I) : A.card = k :=
    (mem_powersetCard.mp (outside_sub hu (mem_inside.mp ha).1)).2
  have ne {A B} (ha : A ∈ I) (hb : B ∈ I) (e : Z \ A = Z \ B) : A = B :=
    (flip_eq (az ha)).symm.trans ((congrArg (Z \ ·) e).trans (flip_eq (az hb)))
  have one : (I.filter (fun A => Z \ A ∈ F)).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨ha,aa⟩ := mem_filter.mp ha
    obtain ⟨hb,bb⟩ := mem_filter.mp hb
    obtain ⟨fa,xa⟩ := mem_outside.mp (mem_inside.mp ha).1
    obtain ⟨fb,xb⟩ := mem_outside.mp (mem_inside.mp hb).1
    exact (hf.split_unique fa fb ⟨az ha,aa⟩ ⟨az hb,bb⟩).resolve_right
      fun e => xa (e.symm ▸ mem_sdiff.mpr ⟨mem_insert_self ..,xb⟩)
  apply (narrow_erase I r _ one).trans
  apply Nat.add_le_add_left
  have good {A} (ha : A ∈ I.filter fun A => Z \ A ∉ F) :
      Z \ A ∈ (missing X k F x).filter fun M => partnerIn x (outside F x) M W := by
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have hh := (mem_inside.mp ha).1
    refine mem_filter.mpr ⟨mem_missing.mpr ⟨mem_star.mpr
      ⟨sdiff_subset.trans (insert_subset hx sw),?_,mem_sdiff.mpr
        ⟨mem_insert_self ..,(mem_outside.mp hh).2⟩⟩,h⟩,sdiff_subset,?_⟩
    · rw [card_sdiff_of_subset (az ha),ca ha,cz]; omega
    · change Z \ (Z \ A) ∈ outside F x
      rwa [flip_eq (az ha)]
  apply card_le_card_of_injOn (fun p => (Z \ p.1,Z \ p.2))
  · intro p hp
    obtain ⟨ha,hb,e,i⟩ := mem_narrow.mp hp
    have a := (mem_filter.mp ha).1
    have b := (mem_filter.mp hb).1
    exact mem_narrow.mpr ⟨good ha,good hb,fun g => e (ne a b g),
      (flip_card (az a) (az b) cz (ca a) (ca b)).le.trans i⟩
  intro p hp q hq e
  obtain ⟨a,b,_⟩ := mem_narrow.mp hp
  obtain ⟨c,d,_⟩ := mem_narrow.mp hq
  exact Prod.ext (ne (mem_filter.mp a).1 (mem_filter.mp c).1 (congrArg Prod.fst e))
    (ne (mem_filter.mp b).1 (mem_filter.mp d).1 (congrArg Prod.snd e))

end Furedi.Small
