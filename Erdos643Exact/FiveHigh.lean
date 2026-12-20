module

public import Erdos643Exact.FiveHighRule

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Above thirty percent of a star, n=42..105. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma five_high (hn : 42 ≤ X.card) (hr : X.card ≤ 105) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hd : 0.30*S X.card 5 ≤ degree F x) : (missing X 5 F x).card ≤ 1 := by
  rcases le_or_gt X.card 52 with h0|h0
  · refine five_mark (i := 41) (M₀ := 0.11497) (a := 1.3248) (t := 0.215)
      (r := 1.27389) (b := 0.2394) (by decide) (by omega) hx hu hf hc hi
      (five_linear (i := 41) (j := 51) (by decide) (by omega) (by omega)
        hx hu hf hc hi hd (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial]
  rcases le_or_gt X.card 69 with h1|h1
  · refine five_mark (i := 52) (M₀ := 0.14747) (a := 1.4578) (t := 0.266)
      (r := 1.3624) (b := 0.28524) (by decide) (by omega) hx hu hf hc hi
      (five_linear (i := 52) (j := 68) (by decide) (by omega) (by omega)
        hx hu hf hc hi hd (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial]
  rcases le_or_gt X.card 86 with h2|h2
  · refine five_mark (i := 69) (M₀ := 0.17661) (a := 1.5847) (t := 0.306)
      (r := 1.44093) (b := 0.3205) (by decide) (by omega) hx hu hf hc hi
      (five_linear (i := 69) (j := 85) (by decide) (by omega) (by omega)
        hx hu hf hc hi hd (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial]
  rcases le_or_gt X.card 97 with h3|h3
  · refine five_mark (i := 86) (M₀ := 0.19433) (a := 1.6636) (t := 0.327)
      (r := 1.48589) (b := 0.33863) (by decide) (by omega) hx hu hf hc hi
      (five_linear (i := 86) (j := 96) (by decide) (by omega) (by omega)
        hx hu hf hc hi hd (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial]
  rcases le_or_gt X.card 102 with h4|h4
  · refine five_mark (i := 97) (M₀ := 0.20274) (a := 1.7005) (t := 0.337)
      (r := 1.5083) (b := 0.34731) (by decide) (by omega) hx hu hf hc hi
      (five_linear (i := 97) (j := 101) (by decide) (by omega) (by omega)
        hx hu hf hc hi hd (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial]
  rcases le_or_gt X.card 104 with h5|h5
  · refine five_mark (i := 102) (M₀ := 0.20588) (a := 1.7147) (t := 0.34)
      (r := 1.51516) (b := 0.34981) (by decide) (by omega) hx hu hf hc hi
      (five_linear (i := 102) (j := 103) (by decide) (by omega) (by omega)
        hx hu hf hc hi hd (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial]
  · refine five_mark (i := 104) (M₀ := 0.20717) (a := 1.72) (t := 0.342)
      (r := 1.51976) (b := 0.35162) (by decide) (by omega) hx hu hf hc hi
      (five_linear (i := 104) (j := 104) (by decide) (by omega) (by omega)
        hx hu hf hc hi hd (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [Nat.choose_eq_factorial_div_factorial]

end Furedi.Small
