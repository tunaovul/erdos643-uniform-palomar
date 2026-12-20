module

public import Erdos643Exact.PriceValid

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Integer upper bound for the sum of positive parts. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

def base4 (n : ℕ) := target4 n - target4 (n-1)

def excess4 (n lo hi : ℕ) :=
  let v := n-1
  (v-1)*(4*target4 n-(lo+v*base4 n))^2/(v*(hi-base4 n))+1

def room (n lo hi : ℕ) :=
  decide (11 ≤ n) && decide (lo ≤ hi) && decide (hi ≤ target4 n) &&
  decide (target4 (n-1) ≤ target4 n) && decide (base4 n < hi) &&
  decide (lo+(n-1)*base4 n ≤ 4*target4 n)

lemma room_sound (e : room n lo hi = true) :
    11 ≤ n ∧ lo ≤ hi ∧ hi ≤ target4 n ∧ baseline n < hi ∧
    ((n-1-1:ℕ):ℝ)*(4*(bound n 4:ℝ)-lo-((n-1:ℕ):ℝ)*baseline n)^2 ≤
      ((n-1:ℕ):ℝ)*(hi-baseline n)*excess4 n lo hi := by
  simp only [room,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨hn,hl⟩,hu⟩,h⟩,g⟩,a⟩ := e
  have b : (base4 n:ℝ) = baseline n := by
    rw [base4,Nat.cast_sub h,target4_eq,target4_eq,baseline]
  rw [← b]
  refine ⟨hn,hl,hu,Nat.cast_lt.mpr g,?_⟩
  have d : 0 < (n-1)*(hi-base4 n) := Nat.mul_pos (by omega) (by omega)
  have t : (n-1-1)*(4*target4 n-(lo+(n-1)*base4 n))^2 ≤
      (n-1)*(hi-base4 n)*excess4 n lo hi := by
    unfold excess4
    exact (Nat.lt_mul_div_succ _ d).le
  have f := Nat.cast_le (α := ℝ) |>.mpr t
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub a,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub g.le,
    target4_eq,← sub_sub] at f
  exact f

end Furedi.Small.Four
