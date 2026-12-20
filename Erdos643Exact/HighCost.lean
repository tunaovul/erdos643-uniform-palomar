module

public import Erdos643Exact.ShortBound

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Charge intersections of size four and larger using the unrestricted union count. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {a c l z w b₁ b₂ : ℕ}

lemma high_arith (hs : weight c 4*b₁ ≤ weight c 4*b₂+h*w)
    (ht : (c+1)*b₂ ≤ 10*z)
    (hw : cliqueSize k h*w ≤ (2*k-1).choose k*z)
    (hh : h < k)
    (ha : 6*h*(2*k-1).choose k ≤ a*(c+2)*(c+3)*cliqueSize k h) :
    (c+1)*b₁ ≤ (10+a)*z := by
  have hp := cliqueSize_pos hh
  have g : (c+1)*h*w ≤ weight c 4*a*z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*cliqueSize k h by omega)
    linarith only [Nat.mul_le_mul_left (6*(c+1)*h) hw,
      Nat.mul_le_mul_right ((c+1)*z) ha,
      congrArg (fun v => v*a*z*cliqueSize k h) (weight_four c)]
  have e : 0 < weight c 4 := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ e
  linarith only [g,Nat.mul_le_mul_left (c+1) hs,Nat.mul_le_mul_left (weight c 4) ht]

lemma high_bound (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k) (hk : 4 ≤ k)
    (hd : 16 ≤ X.card-2*k+1)
    (hl : l ≤ X.card-2*k)
    (ha : 6*h*fastChoose (2*k-1) k ≤ a*(l+2)*(l+3)*fastChoose (2*k-2-h) (k-1-h)) :
    (X.card-2*k+1)*collisions (outside F x) ≤
      (10+a)*((outside F x).card*(missing X k F x).card) := by
  rw [fastChoose_eq,fastChoose_eq] at ha
  refine high_arith (split_hits hs _) (two_three hn hx hu hf hc hs hh hk hd)
    (weight_upper (by omega) hn hx hu hf hs (by omega)) (by omega) (ha.trans ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

end Furedi.Small
