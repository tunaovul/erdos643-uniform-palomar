module

public import Erdos643Exact.FiveCollision

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! If no outside edges share four points, one missing edge is the limit. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma five_early_arith {m q j g : ℕ} (hl : 18 ≤ n) (hr : n ≤ 21)
    (hm : n-10+1 ≤ m) (hq : q = m+(n-1)/5)
    (ha : 5*(n-10+1)*j ≤ 41*(q*m))
    (hg : q*5 ≤ g+m) (he : g^2 ≤ (n-1)*(j+g)) : False := by
  subst q
  interval_cases n <;> norm_num at ha he hg hm <;>
    nlinarith only [Nat.mul_le_mul_left g hg,Nat.mul_le_mul_left m hg,
      Nat.mul_le_mul_left m hm,ha,he,hg,hm]

lemma five_local (hn : 18 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hs : SmallInter (outside F x) 3) : (missing X 5 F x).card ≤ 1 := by
  have g := five_collisions hn hx hu hf hc hs
  rcases le_or_gt X.card 21 with hr|hr
  · by_contra! h
    have hg := distinct_good (by decide) hx hu (fun _ _ g h' ne => (hs g h' ne).trans (by decide))
    rw [sum_degrees (outside_sub hu)] at hg
    exact five_early_arith hn hr (missing_ge_two_weight (by decide) (by omega) hx hu hf hc h)
      (outside_eq (by decide) hx hu hc) g hg (good_collision (by decide) (by omega) hx hu hf)
  apply collision_finish (a := 9) (by decide) (by omega) hx hu hf hc hs (by decide) _ (by omega)
  rw [show 2*5=10 by decide]
  rw [mul_assoc 5] at g
  omega

end Furedi.Small
