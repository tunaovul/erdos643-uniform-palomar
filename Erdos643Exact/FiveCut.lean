module

public import Erdos643Exact.FiveInterval

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Convert the crossing test into pointwise excess bounds. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {i j : ℕ} {q : ℝ}

lemma five_all (hn : 53 ≤ X.card) (hm : MaxDegree F X x) (h : surplus X.card 5 F x ≤ z) :
    ∀ w ∈ X, surplus X.card 5 F w ≤ z :=
  fun w hw => (div_le_div_of_nonneg_right (sub_le_sub (hm w hw) le_rfl)
    (S_pos (show 5 ≤ X.card by omega)).le).trans h

lemma five_less (hn : 53 ≤ X.card) (h₂ : X.card ≤ j+1)
    (hm : MaxDegree F X x) (hd : degree F x < q*S X.card 5) (hq : q ≤ z+4/j) :
    ∀ w ∈ X, surplus X.card 5 F w ≤ z := by
  refine five_all hn hm ?_
  rw [surplus_ratio (by decide) (by omega)]
  norm_num only [show 5-1=4 by decide,Nat.cast_ofNat]
  have e : (4:ℝ)/j ≤ 4/((X.card-1:ℕ):ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega))
    exact Nat.cast_le.mpr (by omega)
  linarith only [e,hq,(div_lt_iff₀ (S_pos (show 5 ≤ X.card by omega))).mpr hd]

lemma five_cut (hi₀ : 52 ≤ i) (h₁ : i+1 ≤ X.card) (h₂ : X.card ≤ j+1) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hm : MaxDegree F X x) (hd : degree F x < q*S X.card 5)
    (ga : ((j:ℝ)-4)/630*(1-5/j)^4 + 0.00004 < (1-(z+4/j))*((1-16/i)*(z+4/j)-4/i))
    (gb : ((j:ℝ)-4)/630*(1-5/j)^4 + 0.00004 < (1-q)*((1-16/i)*q-4/i)) :
    ∀ w ∈ X, surplus X.card 5 F w ≤ z := by
  have hn : 53 ≤ X.card := by omega
  apply five_less hn h₂ hm (q := z+4/j) _ le_rfl
  by_contra! e
  have g := five_linear (i := i) (j := j) (M₀ := 1-q) (by omega) h₁ h₂ hx hu hf hc hi e ga
    (by ring_nf at gb ⊢; exact gb)
  have eq := degree_outside F x
  rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at eq
  linarith only [eq,hd,g]

end Furedi.Small
