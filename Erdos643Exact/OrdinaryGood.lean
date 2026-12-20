module

public import Erdos643Exact.LinkTotal

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Apply the link bound at an ordinary point. -/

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

lemma tails_ordinary (he : UniqueExt H W) (hs : G ⊆ H) (a : V) :
    UniqueExt (tails G {a}) (W.erase a) := by
  intro A ha B hb i hi j hj eq
  obtain ⟨da,ha⟩ := mem_tails.mp ha
  obtain ⟨db,hb⟩ := mem_tails.mp hb
  obtain ⟨ia,iw⟩ := mem_inter.mp hi
  obtain ⟨jb,jw⟩ := mem_inter.mp hj
  refine he (hs ha) (hs hb)
    (mem_inter.mpr ⟨mem_union_left _ ia,mem_of_mem_erase iw⟩)
    (mem_inter.mpr ⟨mem_union_left _ jb,mem_of_mem_erase jw⟩) ?_
  rw [erase_union_distrib,erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp da ia),
    erase_eq_of_notMem (disjoint_left.mp db jb),eq]

lemma ordinary_good (hn : 10 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (he : UniqueExt (outside F x) (X.erase x \ U)) (ha : a ∈ X.erase x \ U) :
    (good F x a).card ≤ pieceCap U.card ((X.erase x \ U).card-1) := by
  let G := good F x a
  let K := tails G {a}
  have hs : G ⊆ outside F x := fun _ h => (mem_good.mp h).1
  have h : K ⊆ ((X.erase x).erase a).powersetCard 3 := by
    intro T ht
    obtain ⟨d,t⟩ := mem_tails.mp ht
    refine mem_powersetCard.mpr ⟨subset_erase.mpr
      ⟨subset_union_left.trans (mem_powersetCard.mp (outside_sub hu (hs t))).1,
        by simpa using d⟩,?_⟩
    rw [tail_size (hs.trans (outside_sub hu)) ht,card_singleton]
  have m : Meeting K := by
    intro A ha B hb
    obtain ⟨da,ha⟩ := mem_tails.mp ha
    obtain ⟨db,hb⟩ := mem_tails.mp hb
    have a' : a ∉ A := by simpa using da
    have b' : a ∉ B := by simpa using db
    simpa [a',b'] using good_meet (by decide) (by omega) hx hu hf ha hb
  have e : (X.erase x).erase a \ U = (X.erase x \ U).erase a := by
    ext; simp; tauto
  have t := link_total (U := U) h (by rw [e]; exact tails_ordinary he hs a) m
  rw [e,card_erase_of_mem ha,show K = tails G {a} from rfl,card_tails,through,
    filter_true_of_mem (fun A h => singleton_subset_iff.mpr (mem_good.mp h).2.1)] at t
  exact t

end Four
end Furedi.Small
