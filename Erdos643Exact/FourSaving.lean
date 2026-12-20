module

public import Erdos643Exact.FourHits

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Induction at n−1 supplies a saving of 3m²/v in the load. -/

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

lemma load_saving (hn : 10 ≤ X.card) (hi : ∀ y ∈ X, Upper (X.erase y) 4)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) :
    let m := (missing X 4 F x).card
    let v := X.card-1
    v*loadCount X F x+3*m^2 ≤ v*(outside F x).card*m := by
  let M := missing X 4 F x
  let Y := X.erase x
  have e : ∑ y ∈ Y, deg M y = M.card*3 := by
    have hg : M ⊆ X.powersetCard 4 := fun _ ha =>
      mem_powersetCard.mpr ⟨(mem_star.mp (mem_missing.mp ha).1).1,
        (mem_star.mp (mem_missing.mp ha).1).2.1⟩
    have d : M.filter (x ∈ ·) = M := filter_true_of_mem fun _ ha =>
      (mem_star.mp (mem_missing.mp ha).1).2.2
    have g := sum_erase_add (f := deg M) X hx
    rw [sum_degrees hg,show deg M x = M.card by rw [deg,d]] at g
    unfold Y
    omega
  have h : (M.card*3)^2 ≤ (X.card-1)*(∑ y ∈ Y, deg M y * deg (outside F x) y) := by
    rw [← e,← card_erase_of_mem hx]
    apply (sq_sum_le_card_mul_sum_sq (s := Y) (f := deg M)).trans
    apply Nat.mul_le_mul_left
    refine sum_le_sum fun y hy => ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (missing_degree (by decide) (by omega) hi hu hf hc hx hy)
  unfold M Y at h
  dsimp only
  linarith only [h,Nat.mul_le_mul_left (X.card-1) (hits hx hu hf)]

end Four
end Furedi.Small
