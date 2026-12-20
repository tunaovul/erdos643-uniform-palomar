module

public import Erdos643Exact.GoodCollision

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bound good collisions at intersections two, three, and above three. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {v c d a : ℕ}

lemma weight_three (c : ℕ) : 2*weight c 3 = (c+1)*(c+2) := by
  rw [weight,Nat.choose_symm_of_eq_add (b := 2) (by omega),show c+3-1=c+2 by omega]
  have e := Nat.add_one_mul_choose_eq (c+1) 1
  rw [Nat.choose_one_right] at e
  linarith only [e]

lemma weight_four (c : ℕ) : 6*weight c 4 = (c+1)*(c+2)*(c+3) := by
  rw [weight,Nat.choose_symm_of_eq_add (b := 3) (by omega),show c+4-1=c+3 by omega]
  have e := Nat.add_one_mul_choose_eq (c+2) 2
  have g := weight_three c
  rw [weight,Nat.choose_symm_of_eq_add (b := 2) (by omega),show c+3-1=c+2 by omega] at g
  linarith only [e,Nat.mul_le_mul_right (c+3) g.le,Nat.mul_le_mul_right (c+3) g.ge]

def lowMass (H : Finset (Finset V)) (c r : ℕ) :=
  Furedi.offDiag H (fun A B => shortWeight c r (A ∩ B).card)

def hitMass (H : Finset (Finset V)) (r : ℕ) :=
  Furedi.offDiag H (fun A B => if (A ∩ B).card = r then r else 0)

lemma hit_le (H : Finset (Finset V)) (c r : ℕ) :
    weight c r*hitMass H r ≤ r*lowMass H c r := by
  unfold hitMass lowMass Furedi.offDiag
  simp_rw [mul_sum]
  refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
  split
  · rename_i e
    rw [e,shortWeight,ite_eq_left le_rfl,mul_comm]
  rw [mul_zero]
  omega

lemma low_collisions (hs : SmallInter H h) (hh : h ≤ 3) (hc : 1 ≤ c) :
    (c+1)*collisions H ≤ 2*lowMass H c h := by
  unfold collisions lowMass Furedi.offDiag
  simp_rw [mul_sum]
  refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have he := hs ha hb ne.symm
  rw [shortWeight,ite_eq_left he,hits2]
  split
  · rcases show (A ∩ B).card = 2 ∨ (A ∩ B).card = 3 by omega with e|e
    · rw [e,weight_two,mul_comm]
    · rw [e,weight_three]
      exact Nat.mul_le_mul_left _ (by omega)
  rw [mul_zero]
  omega

lemma split_hits (hs : SmallInter H h) (c : ℕ) :
    weight c 4*collisions H ≤ weight c 4*(hitMass H 2+hitMass H 3)+
      h*Furedi.offDiag H (fun A B => weight c (A ∩ B).card) := by
  unfold collisions hitMass Furedi.offDiag
  simp_rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  have he := hs ha hb ne.symm
  by_cases e : 4 ≤ (A ∩ B).card
  · apply le_trans _ (Nat.le_add_left ..)
    rw [mul_comm]
    apply Nat.mul_le_mul _ (weight_mono _ e)
    unfold hits2
    split <;> omega
  apply le_trans _ (Nat.le_add_right ..)
  apply Nat.mul_le_mul_left
  unfold hits2
  split_ifs <;> omega

end Furedi.Small
