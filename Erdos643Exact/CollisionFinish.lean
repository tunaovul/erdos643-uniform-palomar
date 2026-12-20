module

public import Erdos643Exact.HighCost

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Comparing the Cauchy lower bound with a collision cost. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {d a m g j v q : ℕ}

lemma collision_arith (hk : 3 ≤ k) (hd : 2 ≤ d) (hm : d ≤ m)
    (hq : q = m+v/k) (hv : k ≤ v)
    (hg : q*k ≤ g+m) (hj : g^2 ≤ v*(j+g))
    (ha : d*j ≤ a*(q*m))
    (ht : a*v ≤ (k-1)^2*(d-1)) : False := by
  have h₁ : (k-1)*q < g := by
    have h := Nat.div_pos hv (by omega : 0 < k)
    have e : q*k = (k-1)*q+q := by
      rw [← Nat.succ_mul,show (k-1).succ = k by omega,mul_comm]
    omega
  have h₂ : v+(k-1)*(m-1) ≤ g := by
    have hr : v < (v/k+1)*k := by
      rw [← Nat.div_lt_iff_lt_mul (by omega : 0 < k)]
      omega
    rw [hq,add_mul] at hg
    rw [add_mul,one_mul] at hr
    have e : m*k = (k-1)*(m-1)+(k-1)+m := by
      rw [← Nat.mul_succ,show (m-1).succ=m by omega,← Nat.succ_mul,
        show (k-1).succ=k by omega,mul_comm]
    omega
  have h₃ : (k-1)^2*q*(m-1) < v*j := by
    have e := Nat.mul_lt_mul_of_pos_right h₁ (show 0 < (k-1)*(m-1) from
      Nat.mul_pos (by omega) (by omega))
    linarith only [hj,e,Nat.mul_le_mul_right g h₂]
  have h₄ : m*(d-1) ≤ d*(m-1) := by
    have g₁ : m*(d-1)+m = m*d := by rw [← Nat.mul_succ,show (d-1).succ=d by omega]
    have g₂ : d*(m-1)+d = m*d := by rw [← Nat.mul_succ,show (m-1).succ=m by omega,mul_comm]
    omega
  linarith only [Nat.mul_lt_mul_of_pos_left h₃ (show 0 < d by omega),
    Nat.mul_le_mul_left v ha,Nat.mul_le_mul_right (q*m) ht,
    Nat.mul_le_mul_left ((k-1)^2*q) h₄]

lemma collision_finish (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (ha : (X.card-2*k+1)*collisions (outside F x) ≤
      a*((outside F x).card*(missing X k F x).card))
    (ht : a*(X.card-1) ≤ (k-1)^2*(X.card-2*k)) :
    (missing X k F x).card ≤ 1 := by
  by_contra! hm
  have e := distinct_good (by omega) hx hu (fun _ _ g h' ne => (hs g h' ne).trans (by omega))
  rw [sum_degrees (outside_sub hu)] at e
  exact collision_arith hk (by omega) (missing_ge_two_weight hk hn hx hu hf hc hm)
    (outside_eq (by omega) hx hu hc) (by omega) e (good_collision (by omega) hn hx hu hf)
    ha (by rwa [Nat.add_sub_cancel])

end Furedi.Small
