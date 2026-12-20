module

public import Erdos643Exact.HitExcess

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bound the family avoiding a triple with a prescribed number of extensions. -/

@[expose] public section

noncomputable section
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

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

def insideCap (u : ℕ) := if 8 ≤ u then bound u 4 else u.choose 4

def avoidCap (n w : ℕ) :=
  insideCap (n-3-w) + ((n-3+1).choose 4-(n-3-w).choose 4)/(w+1)

lemma hit_inside (hu : F ⊆ X.powersetCard k) (B : Finset V) :
    hitCount F B + (inside F (X \ B)).card = F.card := by
  have eq : inside F (X \ B) = F.filter (Disjoint B) := by
    ext A
    rw [mem_inside,mem_filter,subset_sdiff,disjoint_comm]
    have h := fun e => (mem_powersetCard.mp (hu (show A ∈ F from e))).1
    tauto
  rw [hitCount,eq,add_comm]
  exact card_filter_add_card_filter_not _

lemma inside_four (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hs : U ⊆ X) (hl : U.card < X.card) : (inside F U).card ≤ insideCap U.card := by
  have a : inside F U ⊆ U.powersetCard 4 := fun A ha => mem_powersetCard.mpr
    ⟨(mem_inside.mp ha).2,(mem_powersetCard.mp (hu (mem_inside.mp ha).1)).2⟩
  unfold insideCap
  split
  · rename_i h
    have he : Upper U 4 := by
      rcases h.eq_or_lt with e|e
      · exact upper_double (by decide) e.symm
      exact hi U hs e hl
    exact he _ a (hf.mono (filter_subset ..))
  exact (card_le_card a).trans_eq (card_powersetCard ..)

lemma avoid_four (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (ht : T ∈ X.powersetCard 3) :
    (inside F (X \ T)).card ≤ avoidCap X.card (through F T).card := by
  let W := extSet X F T
  let H := inside F (X \ T)
  let U := (X \ T) \ W
  have e : W.card = (through F T).card := ext_card (by decide) hu ht
  have a := packing_exact (by decide) hu hf ht
  have c : U.card = X.card-3-W.card := by
    unfold U
    rw [card_sdiff_of_subset (show W ⊆ X \ T from filter_subset ..),
      card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2]
  have ha : 3 ≤ X.card := (mem_powersetCard.mp ht).2.symm.le.trans
    (card_le_card (mem_powersetCard.mp ht).1)
  have p := inside_four hu hf hi (show U ⊆ X from sdiff_subset.trans sdiff_subset) (by omega)
  have b : H ⊆ inside F U ∪ mixed H W := by
    intro A hA
    by_cases h : (A ∩ W).Nonempty
    · exact mem_union_right _ (mem_filter.mpr ⟨hA,h⟩)
    obtain ⟨hA,hs⟩ := mem_inside.mp hA
    exact mem_union_left _ (mem_inside.mpr ⟨hA,fun i hi => mem_sdiff.mpr
      ⟨hs hi,fun hw => h ⟨i,mem_inter.mpr ⟨hi,hw⟩⟩⟩⟩)
  apply ((card_le_card b).trans (card_union_le ..)).trans
  rw [avoidCap,← e,← c]
  apply Nat.add_le_add p
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [mul_comm,c]
  change (W.card+1)*(mixed H W).card+(X.card-3-W.card).choose 4 ≤ (X.card-3+1).choose 4 at a
  omega

end Four
end Furedi.Small
