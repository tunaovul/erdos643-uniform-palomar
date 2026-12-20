module

public import Erdos643Exact.FourLocal

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Use the two endpoints of the quadratic union inequality. -/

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

lemma union_forbid {v m l u d c r : ℕ} (hv : 3 ≤ v) (hl : l ≤ m) (hu : m ≤ u)
    (a : v*c+v*(l+r)*l < v*((l+r)*d)+3*l^2)
    (b : v*c+v*(u+r)*u < v*((u+r)*d)+3*u^2)
    (e : v*((m+r)*d)+3*m^2 ≤ v*c+v*(m+r)*m) : False := by
  rcases hl.eq_or_lt with he|he
  · subst l; exact a.not_ge e
  have eq : v = v-3+3 := (Nat.sub_add_cancel hv).symm
  have e₁ : u = u-m+m := (Nat.sub_add_cancel hu).symm
  have e₂ : m = m-l+l := (Nat.sub_add_cancel hl).symm
  generalize v-3 = x at eq
  generalize u-m = y at e₁
  generalize m-l = z at e₂
  have p : 0 < z := by omega
  rw [eq] at a b e
  rw [e₁,e₂] at b
  rw [e₂] at e
  linarith only [Nat.mul_le_mul_left y a.le,Nat.mul_lt_mul_of_pos_left b p,
    Nat.mul_le_mul_left (y+z) e,Nat.zero_le (x*y*z^2),Nat.zero_le (x*y^2*z)]

def Start (n Q l : ℕ) :=
  let v := n-1
  let r := v/4
  let d := (v-4).choose 3
  let c := v.choose 7
  let u := Q-r
  v*c+v*(l+r)*l < v*((l+r)*d)+3*l^2 ∧
  v*c+v*(u+r)*u < v*((u+r)*d)+3*u^2

lemma start_four {Q l : ℕ} (hn : 10 ≤ X.card) (hi : ∀ i ∈ X, Upper (X.erase i) 4)
    (h₁ : QuadStart X.card 4 Q) (h₂ : Start X.card Q l)
    (h₃ : X.card = 10 ∧ l = 3 ∨ 11 ≤ X.card ∧ l = weight (X.card-8) 3) :
    Centre X 4 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have hq := outside_eq (by decide) hx hu hc
  have h := QuadStart.sound (by decide) (by omega) hi hx hu hf hc hm h₁
  have he := union_improved hn hi hx hu hf hc
  dsimp only at he
  rw [hq] at he
  have e : (missing X 4 F x).card < l := by
    by_contra! hl
    exact union_forbid (v := X.card-1) (by omega) hl (by omega) h₂.1 h₂.2 he
  rcases h₃ with ⟨a,b⟩|⟨a,b⟩
  · by_contra! g
    have := missing_ge_two_weight (by decide) (by omega) hx hu hf hc g
    omega
  exact missing_four a hi hx hu hf hc (e.trans_eq b)

end Four
end Furedi.Small
