module

public import Erdos643Exact.GraphRate

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Summing an affine upper bound on graph losses. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

variable {p : Rates} {lo hi P Q : ℕ}

def Rates.fee (p : Rates) (X : Finset V) (hi : ℕ) (F : Finset (Finset V)) (x y z : V) :=
  if y = x ∨ z = x then p.centre else
  p.price X.card hi (degree (col X 4 F y z) x)
    (hitPair (core F x) y z) (hitPair (outside F x) y z)

lemma fee_swap (p : Rates) (X : Finset V) (hi : ℕ) (F : Finset (Finset V)) (x y z : V) :
    p.fee X hi F x y z = p.fee X hi F x z y := by
  simp only [Rates.fee,hitPair,show ({y,z}:Finset V) = {z,y} by ext; simp [or_comm],col_comm X 4 F y z,or_comm (a := y = x)]

lemma fee_sum (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hc : F.card = bound X.card 4)
    (he : 0 ≤ p.extra)
    (h : across (X.erase x) (over F (baseline X.card) hi) ≤ e) :
    across X (p.fee X hi F x) ≤ p.total X.card (degree F x) e := by
  let Y := X.erase x
  have a : across Y (p.fee X hi F x) =
      across Y (fun y z => p.const+p.point*colSize X (core F x) y z+
        p.present*hitPair (core F x) y z+p.outer*hitPair (outside F x) y z+
        p.extra*over F (baseline X.card) hi y z) := by
    refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
    have yx := (mem_erase.mp hy).1
    have zx := (mem_erase.mp (mem_erase.mp hz).2).1
    have sz : hitPair F y z = hitPair (core F x) y z + hitPair (outside F x) y z := by
      rw [hitPair,hitPair,hitPair,hit_split F x,Nat.cast_add]
    simp only [Rates.fee,ite_eq_right (not_or.mpr ⟨yx,zx⟩),Rates.price,over,sz,colSize,core_col yx zx,degree]
  have g₁ : ∀ y, p.fee X hi F x x y = p.centre := fun y => ite_eq_left (.inl rfl)
  have g₂ : ∀ y, p.fee X hi F x y x = p.centre := fun y => ite_eq_left (.inr rfl)
  unfold Y at a
  rw [across_erase hx,a]
  simp_rw [g₁,g₂,sum_const,nsmul_eq_mul,across_add,across_mul,across_const,core_size hu hx,
    core_sum hu hx,hit_sum (outside_sub (x := x) hu),card_erase_of_mem hx]
  have eq := degree_outside F x
  rw [hc] at eq
  unfold Rates.total
  linarith only [mul_le_mul_of_nonneg_left h he,
    congrArg (fun z => p.outer*(8*((X.card-1-1:ℕ):ℝ)-12)*z) eq]

end Four
end Furedi.Small
