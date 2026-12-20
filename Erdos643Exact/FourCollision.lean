module

public import Erdos643Exact.FourLoad

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keep all one-point intersections as well as good collisions. -/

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

lemma combined_collision (hn : 10 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F) (hs : SmallInter (outside F x) 2) :
    let G := outside F x
    let m := (missing X 4 F x).card
    let v := X.card-1
    2*(4*G.card)^2+(v-8)*(v*collisions G) ≤
      v*(4*loadCount X F x+2*(m*(m-1))+8*G.card) := by
  intro G m v
  have h : 2*offDiag G (fun A B => (A ∩ B).card.choose 1)+(v-8)*collisions G ≤
      2*lowMass G (X.card-8) 2 := by
    unfold lowMass collisions offDiag
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro A ha
    apply sum_le_sum
    intro B hb
    obtain ⟨ne,hb⟩ := mem_erase.mp hb
    have e := hs ha hb ne.symm
    rw [Nat.choose_one_right,shortWeight,ite_eq_left e,hits2]
    rcases show (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 ∨ (A ∩ B).card = 2 by omega with a|a|a
    · rw [a]; simp
    · rw [a,weight_one]; simp
    · rw [a,weight_two,ite_eq_left le_rfl]; unfold v; omega
  have he := codegree_cauchy (outside_sub hu (x := x)) 1
  rw [Nat.choose_one_right,Nat.choose_one_right,card_erase_of_mem hx] at he
  have g := two_load (by omega) hx hu hf hs
  change lowMass G (X.card-8) 2 ≤ 2*loadCount X F x+m*(m-1) at g
  change (G.card*4)^2 ≤ v*(offDiag G (fun A B => (A ∩ B).card.choose 1)+G.card*4) at he
  linarith only [he,Nat.mul_le_mul_left v h,Nat.mul_le_mul_left v g]

end Four
end Furedi.Small
