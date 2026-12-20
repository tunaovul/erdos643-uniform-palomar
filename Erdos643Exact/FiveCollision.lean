module

public import Erdos643Exact.ChargeFive

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A collision cost of 41/5 at maximum intersection three. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {c d q m j a l s t : ℕ}

lemma joint_collisions (hs : SmallInter H 3) (hc : 1 ≤ c) :
    (c+2)*(c+1)*collisions H ≤ 2*((c-1)*lowMass H c 2+3*lowMass H c 3) := by
  unfold collisions lowMass Furedi.offDiag
  simp_rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have he := hs ha hb ne.symm
  rw [hits2,shortWeight,shortWeight,ite_eq_left he]
  split
  · rcases show (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 by omega with e|e
    · rw [e,ite_eq_left le_rfl,weight_two]
      have : c-1+1=c := by omega
      nlinarith
    rw [e,ite_eq_right (by decide : ¬ 3 ≤ 2)]
    linarith only [weight_three c]
  rw [mul_zero]
  omega

lemma five_charge_arith (hc : 1 ≤ c) (hm : m ≤ q)
    (hj : (c+2)*(c+1)*j ≤ 2*((c-1)*a+3*l))
    (ha : a ≤ 2*(q*m)+s) (hl : l ≤ 2*(q*m)+t)
    (h : 10*((c-1)*s+3*t) ≤ m*(m-1)*(21*(c+2))) :
    5*(c+1)*j ≤ 41*(q*m) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c+2 by omega)
  have g : m*(m-1) ≤ q*m := Nat.mul_le_mul hm (Nat.sub_le ..)
  have e : c-1+3=c+2 := by omega
  linarith only [hj,Nat.mul_le_mul_left (c-1) ha,hl,h,Nat.mul_le_mul_right (21*(c+2)) g,
    congrArg (fun v => v*(q*m)) e]

lemma five_collisions (hn : 18 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hs : SmallInter (outside F x) 3) :
    5*(X.card-10+1)*collisions (outside F x) ≤
      41*((outside F x).card*(missing X 5 F x).card) := by
  have h := partner_cost hn hu hf hs
  rw [show X.card-11=X.card-10-1 by omega,show X.card-8=X.card-10+2 by omega] at h
  exact five_charge_arith (by omega) (by rw [outside_eq (by decide) hx hu hc]; omega)
    (joint_collisions hs (by omega)) (charge_five (by omega) hx hu hf 2)
    (charge_five (by omega) hx hu hf 3) h

end Furedi.Small
