module

public import Erdos643Exact.FiveFinite

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! One marking estimate above four fifths of a star for all larger sizes. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma five_finish (hn : 106 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hd : 0.8*S X.card 5 ≤ degree F x) : (missing X 5 F x).card ≤ 1 := by
  have e := degree_outside F x
  rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
  refine five_mark (i := 105) (M₀ := 0.2) (a := 1.7226) (t := 0.342)
    (r := 1.51976) (b := 0.35153) (by decide) hn hx hu hf hc hi
    (by linarith only [e,hd]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Nat.choose_eq_factorial_div_factorial]

end Furedi.Small
