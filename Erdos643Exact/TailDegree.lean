module

public import Erdos643Exact.TailCover

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A putative exception misses at least three tenths of a star. -/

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

lemma pad_full (hn : 200 ≤ n) :
    3*(n-1).choose 3 ≤ 10*padSum n (16*(n-1)/100) := by
  let j := 16*(n-1)/100
  let v := n-1
  have hv : (199:ℝ) ≤ v := by exact_mod_cast (show 199 ≤ v by unfold v; omega)
  have a : 100*(2*(j:ℝ)) ≤ 32*v := by
    exact_mod_cast (show 100*(2*j) ≤ 32*v by unfold j v; omega)
  have b : 309*(v:ℝ) ≤ 1000*(2*(j:ℝ)) := by
    exact_mod_cast (show 309*v ≤ 1000*(2*j) by unfold j v; omega)
  have c := (cubic_pad hv (by positivity) a).1
  have d := pad_cube (j := j) hn (by unfold j; omega)
  rw [show n-1=v from rfl] at d
  change 3*v.choose 3 ≤ 10*padSum n j
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [bin3_le v,c,d,mul_le_mul_of_nonneg_right b (sq_nonneg (v:ℝ)),
    show 0 ≤ (v:ℝ)^3 by positivity]

lemma tail_degree (hn : 200 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : 10*deg F x ≤ 7*(X.card-1).choose 3 := by
  rcases covered_four (by omega) hx hu hf hc hi h (16*(X.card-1)/100) with a|⟨j,hj,ht,b,c⟩
  · have e : deg F x + (outside F x).card = bound X.card 4 :=
      (card_filter_add_card_filter_not _).trans hc
    have g := outside_eq (by decide) hx hu hc
    have t : bound X.card 4 = (X.card-1).choose 3+(X.card-1)/4 := rfl
    have := pad_full hn
    omega
  exact ((pad_stops hn hj (by omega)).not_ge
    ((Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 3 b).trans
      (Nat.le_add_right ..))).trans c)).elim

end Four
end Furedi.Small
