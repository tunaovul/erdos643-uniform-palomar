module

public import Erdos643Exact.ShortCosts

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An upper bound on collisions using the two or three smallest intersection sizes. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {v c d a : ℕ}

lemma lowMass_bound (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (hr : r ≤ 3 ∨ h+r ≤ k) :
    lowMass (outside F x) (X.card-2*k) r ≤
      (2+multBound (X.card-1) k h r)*((outside F x).card*(missing X k F x).card) := by
  apply (short_charge hn hx hu hf hs hh hr).trans
  rw [add_mul]
  apply Nat.add_le_add_left
  rw [Nat.mul_comm _ (multBound ..),Nat.mul_comm (missing X k F x).card]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  rw [outside_eq (by omega) hx hu hc]
  exact (Nat.sub_le ..).trans (Nat.le_add_right ..)

lemma first_bound (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (hl : h ≤ 3) (ht : 2*h ≤ k) :
    (X.card-2*k+1)*collisions (outside F x) ≤
      6*((outside F x).card*(missing X k F x).card) := by
  have g := lowMass_bound hn hx hu hf hc hs hh (Or.inl hl)
  rw [multBound,ite_eq_left (show h+h ≤ k by omega)] at g
  have e := low_collisions hs hl (show 1 ≤ X.card-2*k by omega)
  omega

lemma two_three (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k) (hk : 4 ≤ k)
    (hd : 16 ≤ X.card-2*k+1) :
    (X.card-2*k+1)*(hitMass (outside F x) 2+hitMass (outside F x) 3) ≤
      10*((outside F x).card*(missing X k F x).card) := by
  let z := (outside F x).card*(missing X k F x).card
  have a := lowMass_bound hn hx hu hf hc hs hh (r := 2) (Or.inr hh)
  rw [multBound,ite_eq_left hh] at a
  have b := lowMass_bound hn hx hu hf hc hs hh (r := 3) (Or.inl le_rfl)
  have e : 6*(2+multBound (X.card-1) k h 3) ≤ 4*(X.card-2*k+2) := by
    unfold multBound
    split <;> omega
  have g := hit_le (outside F x) (X.card-2*k) 2
  rw [weight_two] at g
  have l := hit_le (outside F x) (X.card-2*k) 3
  have l' : (X.card-2*k+1)*hitMass (outside F x) 3 ≤ 4*z := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < X.card-2*k+2 by omega)
    have w := weight_three (X.card-2*k)
    have g' := Nat.mul_le_mul_right z e
    unfold z at g' ⊢
    linarith only [l,b,g',
      congrArg (fun v => v*hitMass (outside F x) 3) w]
  rw [mul_add]
  unfold z at l'
  omega

end Furedi.Small
