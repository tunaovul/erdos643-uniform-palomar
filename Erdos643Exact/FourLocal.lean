module

public import Erdos643Exact.FourPolynomial

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Local rank-four conclusion, with no upper bound on n. -/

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

lemma local_four (hn : 11 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hs : SmallInter (outside F x) 2) :
    (missing X 4 F x).card ≤ 1 := by
  by_contra! he
  have hm := missing_ge_two_weight (by decide) (by omega) hx hu hf hc he
  have hg := distinct_good (by decide) hx hu hs
  rw [sum_degrees (outside_sub hu),Nat.mul_comm] at hg
  exact impossible (v := X.card-1) (by omega) (by omega)
    (outside_eq (by decide) hx hu hc) (load_saving (by omega) hi hx hu hf hc)
    (combined_collision (by omega) hx hu hf hs) hg (good_collision (by decide) (by omega) hx hu hf)

lemma missing_four (hn : 11 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hm : (missing X 4 F x).card < weight (X.card-8) 3) :
    (missing X 4 F x).card ≤ 1 := by
  apply local_four hn hi hx hu hf hc
  intro A B ha hb ne
  by_contra! h
  exact hm.not_ge ((weight_mono _ h).trans (weight_le_missing (by omega) hx hu hf ha hb ne rfl
    (by omega)))

lemma union_improved (hn : 10 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) :
    let q := (outside F x).card
    let m := (missing X 4 F x).card
    let v := X.card-1
    v*(q*(v-4).choose 3)+3*m^2 ≤ v*v.choose 7+v*q*m := by
  dsimp only
  linarith only [load_saving hn hi hx hu hf hc,Nat.mul_le_mul_left (X.card-1) (union_load hx hu)]

end Four
end Furedi.Small
