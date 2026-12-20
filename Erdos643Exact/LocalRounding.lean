module

public import Erdos643Exact.Ge9

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Numerical ingredients for the short local recurrence in §5.1. -/

@[expose] public section

namespace Furedi.Small
open Spectral
variable {v u i k a b : ℕ}

def localScale : ℕ := 10000000
def roundUp (a b : ℕ) := a/b+1

lemma rounded (hb : 0 < b) : a ≤ roundUp a b*b := by
  rw [roundUp,Nat.add_mul,one_mul]
  have h := Nat.mod_add_div a b
  rw [mul_comm b] at h
  have := Nat.mod_lt a hb
  omega

def vWeight (v k i : ℕ) := weight (v+1-2*k) i

lemma vWeight_pos (hi : 1 ≤ i) : 0 < vWeight v k i := Nat.choose_pos (by omega)

lemma vWeight_step (hi : 2 ≤ i) (hk : 1 ≤ k) (hv : 2*k ≤ v) :
    (v+1)*vWeight v k i ≤ v*vWeight (v+1) k i := by
  let c := v+1-2*k
  have h := Nat.choose_mul_succ_eq (c+i-1) (i-1)
  rw [Nat.sub_add_cancel (show 1 ≤ c+i by omega),show c+i-(i-1)=c+1 by omega,
    Nat.choose_symm_of_eq_add (n := c+i-1) (b := c) (by omega),
    Nat.choose_symm_of_eq_add (n := c+i) (b := c+1) (by omega)] at h
  have e : vWeight (v+1) k i = (c+i).choose (c+1) := by
    rw [vWeight,weight,show v+1+1-2*k=c+1 by unfold c; omega,show c+1+i-1=c+i by omega]
  rw [e]
  change (v+1)*(c+i-1).choose c ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c+1 by omega)
  have he : (c+1)*(v+1) ≤ v*(c+i) := by
    have h₁ : c+1 ≤ v := by unfold c; omega
    nlinarith
  linarith only [Nat.mul_le_mul_right ((c+i-1).choose c) he,
    congrArg (fun t => v*t) h]

lemma vWeight_mono (hi : 2 ≤ i) (hk : 1 ≤ k) (hv : 2*k ≤ v) (hu : v ≤ u) :
    u*vWeight v k i ≤ v*vWeight u k i := by
  induction u,hu using Nat.le_induction with
  | base => exact le_rfl
  | succ u h ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u by omega)
    linarith only [Nat.mul_le_mul_right (u+1) ih,
      Nat.mul_le_mul_left v (vWeight_step hi hk (show 2*k ≤ u by omega))]

def unitCost (k v i a b : ℕ) :=
  roundUp (localScale*v*a) (b*fastChoose (v+1-2*k+i-1) (i-1))

lemma unitCost_spec (hi : 2 ≤ i) (hk : 1 ≤ k) (hv : 2*k ≤ v) (hu : v ≤ u)
    (hb : 0 < b) :
    localScale*u*a ≤ unitCost k v i a b * b * vWeight u k i := by
  have h : localScale*v*a ≤ unitCost k v i a b * (b*vWeight v k i) := by
    unfold unitCost
    rw [fastChoose_eq,Nat.choose_symm_of_eq_add (b := v+1-2*k) (by omega)]
    exact rounded (Nat.mul_pos hb (vWeight_pos (by omega)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v by omega)
  linarith only [Nat.mul_le_mul_right u h,
    Nat.mul_le_mul_left (unitCost k v i a b * b) (vWeight_mono hi hk hv hu)]

end Furedi.Small
