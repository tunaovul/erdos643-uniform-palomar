module

public import Erdos643Exact.OrdinaryGood

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Incidence bound from a cover of competing extensions. -/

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

def ordinaryCap (v u : ℕ) :=
  let w := v-u
  (w+1)*(w*pieceCap u (w-1)+u.choose 3*4)+u*v.choose 3

lemma ordinary_count (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (su : U ⊆ X.erase x) (he : UniqueExt (outside F x) (X.erase x \ U)) :
    let v := X.card-1
    let m := (missing X 4 F x).card
    (v-U.card+1)*(3*m+4*(v/4)) ≤ ordinaryCap v U.card := by
  intro v m
  let Y := X.erase x
  let W := Y \ U
  let H := outside F x
  have sw : W ⊆ Y := sdiff_subset
  have cy : Y.card = v := card_erase_of_mem hx
  have cw : W.card = v-U.card := by unfold W; rw [card_sdiff_of_subset su,cy]
  have e : Y \ W = U := flip_eq su
  have hg : ∑ a ∈ W, deg H a ≤ W.card*pieceCap U.card (W.card-1)+m := by
    apply (he.good_bound (by decide) hx hu (Subset.refl H)).trans
    apply Nat.add_le_add_right
    exact sum_le_card_nsmul W _ _ fun a ha => ordinary_good (by omega) hx hu hf he ha
  have hh : H ⊆ Y.powersetCard 4 := outside_sub hu
  have h := nonext_count hh (Subset.refl H) W (pure_one (by decide) hx hu hf hi sdiff_subset)
  have a := he.mixed_total (by decide) hh sw
  have g := sum_sdiff (f := deg H) sw
  rw [sum_degrees hh,show H.card = m+v/4 from outside_eq (by decide) hx hu hc] at g
  have h' : 3*m+4*(v/4) ≤ W.card*pieceCap U.card (W.card-1)+
      (Y \ W).card.choose 3*4+(∑ a ∈ Y \ W, deg (mixed H W) a) := by
    norm_num only [show 4-1=3 by decide] at h
    omega
  have y := Nat.mul_le_mul_left (W.card+1) h'
  conv_rhs at y => rw [mul_add]
  have aa : (W.card+1)*(∑ a ∈ Y \ W, deg (mixed H W) a) ≤
      (Y \ W).card*Y.card.choose 3 := a
  have z := y.trans (Nat.add_le_add_left aa _)
  rw [e,cy,cw] at z
  exact z

end Four
end Furedi.Small
