module

public import Erdos643Exact.VarianceCap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A scalar certificate for the first sizes. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a b T R : ℝ} {q : ℕ}

lemma quad_start (ht : 0 < T) (hl : T^2 < 2*R)
    (he : b^2+(T-b)^2 < R)
    (hm : R ≤ a*T) (hm' : R ≤ a^2+(T-a)^2) : b < a := by
  by_contra! g
  have h : T < 2*a := by
    apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [hl,hm]
  linarith only [mul_nonneg (sub_nonneg.mpr g) (by linarith : 0 ≤ a+b-T),he,hm']

def QuadStart (n k q : ℕ) :=
  let T := budget n k
  let b := (bound (n-1) k:ℝ) - (q+1:ℝ)
  0 < T ∧ T^2 < 2*secondMin n k ∧ b^2+(T-b)^2 < secondMin n k

lemma QuadStart.sound (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : MaxDegree F X x) (h : QuadStart X.card k q) : (outside F x).card ≤ q := by
  obtain ⟨a,b⟩ := variance_cap hk hn hi hx hu hf hc hm
  obtain ⟨t,h₁,h₂⟩ := h
  have g := quad_start t h₁ h₂ a b
  exact Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ) |>.mp (by
    rw [Nat.cast_succ]
    linarith only [g]))

end Furedi.Small
