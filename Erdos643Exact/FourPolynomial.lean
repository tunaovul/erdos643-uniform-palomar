module

public import Erdos643Exact.FourCollision

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Positivity of the rank-four collision polynomial. -/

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

lemma polynomial {v m r : ℕ} (hv : 10 ≤ v) (hm : v-6 ≤ m) (hr : r = v/4) :
    v*(4*(m+r)*m+2*(m*(m-1))+8*(m+r)) + (v-8)*(v*(3*m+4*r)) <
      2*(4*(m+r))^2+(v-8)*(3*m+4*r)^2+12*m^2 := by
  let t := r-2
  let j := v-4*r
  let u := m-(v-6)
  have p : 28 ≤ 3*v := by omega
  have e : m = 4*t+2+j+u := by unfold t j u; omega
  have e' : v-8 = 4*t+j := by unfold t j; omega
  have f : m-1 = 4*t+1+j+u := by omega
  have f' : v = 4*t+8+j := by omega
  have g : r = t+2 := by unfold t; omega
  rw [f'] at p
  rw [f,e',e,f',g]
  linarith only [Nat.mul_le_mul_right (u^2) p, Nat.zero_le (j^2*t),Nat.zero_le (j^2*u),
    Nat.zero_le (j^2),Nat.zero_le (j*t^2),Nat.zero_le (j*t*u),Nat.zero_le (j*t),
    Nat.zero_le (j*u),Nat.zero_le j,Nat.zero_le (t^3),Nat.zero_le (t^2*u),Nat.zero_le (t^2),
    Nat.zero_le (t*u),Nat.zero_le t]

lemma impossible {v m q g j a : ℕ} (hv : 10 ≤ v) (hm : v-6 ≤ m) (hq : q = m+v/4)
    (ha : v*a+3*m^2 ≤ v*q*m)
    (hb : 2*(4*q)^2+(v-8)*(v*j) ≤ v*(4*a+2*(m*(m-1))+8*q))
    (hg : 4*q ≤ g+m) (hj : g^2 ≤ v*(j+g)) : False := by
  have he : 3*m+4*(v/4) ≤ g := by omega
  have he' : v ≤ 3*m+4*(v/4) := by omega
  have h : (3*m+4*(v/4))^2 ≤ v*(j+(3*m+4*(v/4))) := by
    linarith only [hj,Nat.mul_le_mul_right g he,Nat.mul_le_mul_left (3*m+4*(v/4)) he,
      Nat.mul_le_mul_left (g-(3*m+4*(v/4))) he',
      congrArg (fun z => z*v) (Nat.sub_add_cancel he),
      congrArg (fun z => z*(3*m+4*(v/4))) (Nat.sub_add_cancel he)]
  subst q
  linarith only [ha,hb,Nat.mul_le_mul_left (v-8) h,polynomial hv hm rfl]

end Four
end Furedi.Small
