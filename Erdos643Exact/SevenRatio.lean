module

public import Erdos643Exact.CrossUpper

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Upper bounds on the two terms in the rank-seven spectral test. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma J_seven : J 7 = 1716 := by
  rw [J,← fastChoose_eq,show fastChoose (2*7-1) 7 = 1716 by decide +kernel]
  norm_num

lemma seven_P (hn : 7 ≤ n) : 12012*P n 7 = ((n:ℝ)-7)*S n 7 := by
  have p := P_formula (by decide : 1 ≤ 7) hn
  rw [J_seven,Nat.cast_ofNat] at p
  linarith only [p]

lemma seven_SD {a b c : ℕ} (ha : 14 ≤ a) (hn : a ≤ n)
    (he : c*fastChoose (a-1) 6 ≤ b*fastChoose (a-1-7) 6) :
    (c:ℝ)*S n 7 ≤ b*D n 7 := by
  rw [fastChoose_eq,fastChoose_eq] at he
  induction n, hn using Nat.le_induction with
  | base =>
    unfold S D
    exact_mod_cast he
  | succ n hn ih =>
    have hd := D_pos (show 2*7 ≤ n by omega)
    have hd' := D_pos (show 2*7 ≤ n+1 by omega)
    have h := (div_le_div_iff₀ hd' hd).mp (S_D_anti (by decide) (by omega))
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) c),
      mul_le_mul_of_nonneg_right ih hd'.le]

lemma seven_R_aux {a : ℕ} (hn : 86 ≤ n) (hr : n ≤ 250)
    (ha : 1 < (a:ℝ)) (hg : a*6 ≤ n-8)
    (hc : ((n:ℝ)*a + 10.5*(a-1:ℝ))*P n 7 ≤ 6.99*((a:ℝ)-1)*D n 7) :
    R n 7*D n 7 + 1.5*P n 7 ≤ D n 7 := by
  have hd := D_pos (show 2*7 ≤ n by omega)
  have hG := G_pos (by decide : 3 ≤ 7) (show 2*7+1 ≤ n by omega)
  have h := G_fraction (by decide : 3 ≤ 7) (show 2*7+1 ≤ n by omega)
    (show a*(7-1) ≤ n-7-1 by omega)
  have p := P_pos (by decide : 1 ≤ 7) (show 7+1 ≤ n by omega)
  have he := unions_formula (by decide : 1 ≤ 7) (show 2*7 ≤ n by omega)
  rw [Nat.cast_ofNat] at he
  have ht : ((a:ℝ)-1)*7*(2*(n.choose (2*7):ℝ)/G n 7) ≤ n*a*P n 7 := by
    rw [← mul_div_assoc,div_le_iff₀ hG]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n*P n 7 by positivity),
      congrArg (fun t : ℝ => ((a:ℝ)-1)*t) he]
  rw [R,div_mul_cancel₀ _ hd.ne']
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith only [ht,hc,mul_le_mul_of_nonneg_left
    (show 700*((n:ℝ)-1) ≤ D n 7 from by
      have e : 175000 ≤ (78:ℕ).choose 6 := by rw [← fastChoose_eq]; decide +kernel
      have aux : 175000 ≤ D n 7 := by
        unfold D
        exact_mod_cast e.trans (Nat.choose_le_choose 6 (show 78 ≤ n-1-7 by omega))
      linarith only [aux,show (n:ℝ) ≤ 250 by exact_mod_cast hr]) (sub_pos.mpr ha).le]

end Furedi.Small

