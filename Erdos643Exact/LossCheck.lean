module

public import Erdos643Exact.RateBand

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Integer version of the graph test. x-y is the linear coefficient
in the second inequality. k is the difference at the crossing. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

def lossOK (b x y k A R J L : ℕ) : Bool :=
  let D := A+L-J
  decide (4 < b) && decide (J < A) && decide (0 < R) &&
    decide (A^2+R*J ≤ R*A) &&
    (decide ((b*(R+x)-(b*y+k))^2 ≤ 4*(b-4)*b*R*L) ||
      decide ((R+x-y)^2 ≤ 4*R*L)) &&
    decide (x+2*J ≤ y+2*L) &&
    (decide (A^2+x*D ≤ D^2+y*D) ||
      (decide (b*A^2+b*x*D ≤ (b-4)*D^2+(b*y+k)*D) &&
       decide (4*(L^2+J^2)+(2*J+x)*k ≤ (2*L+y)*k+8*L*J)))

lemma quad_nat (h : (x-y)^2 ≤ k) :
    (x:ℝ)-y ≤ 0 ∨ ((x:ℝ)-y)^2 ≤ k := by
  rcases le_total x y with e|e
  · exact Or.inl (sub_nonpos.mpr (Nat.cast_le.mpr e))
  right
  have g := Nat.cast_le (α := ℝ) |>.mpr h
  rwa [Nat.cast_pow,Nat.cast_sub e] at g

lemma loss_ok (h : lossOK b x y k A R J L = true) :
    Loss b ((b:ℝ)*(x-y:ℝ)-k) (x-y:ℝ) A R J L := by
  simp only [lossOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,ha⟩,hr⟩,hd⟩,hq⟩,hs⟩,hg⟩ := h
  have a : 0 < A := by omega
  have b' : 4 ≤ b := by omega
  have l : J ≤ A+L := by omega
  have g := Nat.cast_le (α := ℝ) |>.mpr hd
  have e := Nat.cast_le (α := ℝ) |>.mpr hs
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at e g
  refine ⟨by exact_mod_cast hb,by exact_mod_cast a,by exact_mod_cast hr,
    by linarith only [g],Nat.cast_nonneg _,?_,by linarith only [e],?_⟩
  · rcases hq with h|h
    · left
      have t := quad_nat h
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub b',Nat.cast_ofNat] at t
      rwa [show (R:ℝ)*b+(b*(x-y:ℝ)-k) = b*(R+x:ℝ)-(b*(y:ℝ)+k) by ring]
    right
    have t := quad_nat h
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at t
    rwa [← add_sub_assoc]
  rcases hg with t|⟨t,g⟩
  · left
    have f := Nat.cast_le (α := ℝ) |>.mpr t
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub l] at f
    linarith only [f]
  right
  have f := Nat.cast_le (α := ℝ) |>.mpr t
  have f' := Nat.cast_le (α := ℝ) |>.mpr g
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub l,Nat.cast_sub b',
    Nat.cast_ofNat] at f f'
  exact ⟨by linarith only [f],by linarith only [f']⟩

end Furedi.Small.Four
