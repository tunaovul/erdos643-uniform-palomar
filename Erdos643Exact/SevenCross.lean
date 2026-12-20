module

public import Erdos643Exact.CrossGap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The low-excess alternative in the finite crossing range at rank seven. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

def limit7 (n : ℕ) : ℝ :=
  if n ≤ 320 then 0.022 else if n ≤ 520 then 0.06 else if n ≤ 1100 then 0.17 else 0.36

lemma seven_cross (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hx : x ∈ X) (hm : MaxDegree F X x) (hr : X.card ≤ 1100)
    (hd : degree F x ≤ 0.5*S X.card 7) :
    ∀ i ∈ X, surplus X.card 7 F i ≤ limit7 X.card := by
  intro i hii
  have hs := S_pos (show 7 ≤ X.card by omega)
  apply le_trans (b := surplus X.card 7 F x)
  · exact div_le_div_of_nonneg_right (sub_le_sub (hm i hii) le_rfl) hs.le
  apply le_of_lt
  have p := seven_P (show 7 ≤ X.card by omega)
  unfold limit7
  split_ifs with h h'
  · have h₁ : 250 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 250 ≤ X.card-1 by omega)
    have h₂ : (X.card:ℝ) ≤ 320 := by exact_mod_cast (show X.card ≤ 320 by omega)
    apply cross_gap (l := 0.018) (u := 0.024) (r := 0.0261) (by decide) (by omega)
      (erasure_upper (by omega) hi) hx hu hf hc hm hd
    · rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one]
      norm_num
      linarith
    · norm_num
      linarith
    · linarith only [p,hs,mul_le_mul_of_nonneg_right h₂ hs.le]
    all_goals norm_num
  · have h₁ : 320 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 320 ≤ X.card-1 by omega)
    have h₂ : (X.card:ℝ) ≤ 520 := by exact_mod_cast (show X.card ≤ 520 by omega)
    apply cross_gap (l := 0.011) (u := 0.01875) (r := 0.0428) (by decide) (by omega)
      (erasure_upper (by omega) hi) hx hu hf hc hm hd
    · rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one]
      norm_num
      linarith
    · norm_num
      linarith
    · linarith only [p,hs,mul_le_mul_of_nonneg_right h₂ hs.le]
    all_goals norm_num
  · have h₁ : 520 ≤ ((X.card-1:ℕ):ℝ) := by exact_mod_cast (show 520 ≤ X.card-1 by omega)
    have h₂ : (X.card:ℝ) ≤ 1100 := by exact_mod_cast (show X.card ≤ 1100 by omega)
    apply cross_gap (l := 0.005) (u := 0.01154) (r := 0.091) (by decide) (by omega)
      (erasure_upper (by omega) hi) hx hu hf hc hm hd
    · rw [Nat.cast_sub (show 1 ≤ X.card by omega),Nat.cast_one]
      norm_num
      linarith
    · norm_num
      linarith
    · linarith only [p,hs,mul_le_mul_of_nonneg_right h₂ hs.le]
    all_goals norm_num

lemma seven_half (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hx : x ∈ X) (hr : X.card ≤ 1100)
    (hd : 0.5*S X.card 7 < degree F x) :
    (missing X 7 F x).card ≤ 1 := by
  have e := degree_outside F x
  rw [outside_eq (by decide) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
  have hs := S_pos (show 7 ≤ X.card by omega)
  have p := seven_P (show 7 ≤ X.card by omega)
  have hb : ((missing X 7 F x).card:ℝ) ≤ 0.5*S X.card 7 := by linarith only [e,hd]
  apply seven_finish (by omega) hx hu hf hc hi
  refine Or.inr (Or.inr ?_)
  rcases le_or_gt X.card 520 with h|h
  · refine Or.inl ⟨?_,hn⟩
    have g := D_delete (a := 5) (by decide : 2 ≤ 7) (show 7+1 ≤ X.card by omega) (by omega)
    norm_num at g
    by_contra! a
    apply union_gap (by decide) (by omega) hx hu hf hc a.le hb (by linarith)
    linarith only [p,g,hs,mul_le_mul_of_nonneg_right
      (show (X.card:ℝ) ≤ 520 by exact_mod_cast h) hs.le]
  refine Or.inr ⟨?_,h⟩
  have g := D_delete (a := 12) (by decide : 2 ≤ 7) (show 7+1 ≤ X.card by omega) (by omega)
  norm_num at g
  by_contra! a
  apply union_gap (by decide) (by omega) hx hu hf hc a.le hb (by linarith)
  linarith only [p,g,hs,mul_le_mul_of_nonneg_right
    (show (X.card:ℝ) ≤ 1100 by exact_mod_cast hr) hs.le]

end Furedi.Small
