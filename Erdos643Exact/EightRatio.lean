module

public import Erdos643Exact.UnionGap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Upper bounds on the two terms in the rank-eight spectral test. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma J_eight : J 8 = 6435 := by
  rw [J,← fastChoose_eq,show fastChoose (2*8-1) 8 = 6435 by decide +kernel]
  norm_num

lemma eight_P (hn : 8 ≤ n) : 51480*P n 8 = ((n:ℝ)-8)*S n 8 := by
  have p := P_formula (by decide : 1 ≤ 8) hn
  rw [J_eight,Nat.cast_ofNat] at p
  linarith only [p]

lemma eight_SD {a b c : ℕ} (ha : 16 ≤ a) (hn : a ≤ n)
    (he : c*fastChoose (a-1) 7 ≤ b*fastChoose (a-1-8) 7) :
    (c:ℝ)*S n 8 ≤ b*D n 8 := by
  rw [fastChoose_eq,fastChoose_eq] at he
  induction n, hn using Nat.le_induction with
  | base =>
    unfold S D
    exact_mod_cast he
  | succ n hn ih =>
    have hd := D_pos (show 2*8 ≤ n by omega)
    have hd' := D_pos (show 2*8 ≤ n+1 by omega)
    have h := (div_le_div_iff₀ hd' hd).mp (S_D_anti (by decide) (by omega))
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) c),
      mul_le_mul_of_nonneg_right ih hd'.le]

lemma eight_R_aux {a : ℕ} (hn : 111 ≤ n) (hr : n ≤ 600)
    (ha : 1 < (a:ℝ)) (hg : a*7 ≤ n-9)
    (hc : ((n:ℝ)*a + 12*(a-1:ℝ))*P n 8 ≤ 7.99*((a:ℝ)-1)*D n 8) :
    R n 8*D n 8 + 1.5*P n 8 ≤ D n 8 := by
  have hd := D_pos (show 2*8 ≤ n by omega)
  have hG := G_pos (by decide : 3 ≤ 8) (show 2*8+1 ≤ n by omega)
  have h := G_fraction (by decide : 3 ≤ 8) (show 2*8+1 ≤ n by omega)
    (show a*(8-1) ≤ n-8-1 by omega)
  have p := P_pos (by decide : 1 ≤ 8) (show 8+1 ≤ n by omega)
  have he := unions_formula (by decide : 1 ≤ 8) (show 2*8 ≤ n by omega)
  rw [Nat.cast_ofNat] at he
  have ht : ((a:ℝ)-1)*8*(2*(n.choose (2*8):ℝ)/G n 8) ≤ n*a*P n 8 := by
    rw [← mul_div_assoc,div_le_iff₀ hG]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n*P n 8 by positivity),
      congrArg (fun t : ℝ => ((a:ℝ)-1)*t) he]
  rw [R,div_mul_cancel₀ _ hd.ne']
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith only [ht,hc,mul_le_mul_of_nonneg_left
    (show 800*((n:ℝ)-1) ≤ D n 8 from by
      have e : 480000 ≤ (102:ℕ).choose 7 := by rw [← fastChoose_eq]; decide +kernel
      have aux : 480000 ≤ D n 8 := by
        unfold D
        exact_mod_cast e.trans (Nat.choose_le_choose 7 (show 102 ≤ n-1-8 by omega))
      linarith only [aux,show (n:ℝ) ≤ 600 by exact_mod_cast hr]) (sub_pos.mpr ha).le]

end Furedi.Small
