module

public import Erdos643Exact.RectMoment

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The squared operator acts by a scalar on each successive moment quotient. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral.Rect
variable {V : Type*} [DecidableEq V] {X A I : Finset V} {F H S T : Finset (Finset V)}
    {f g : Finset V → ℝ} {k l i j n : ℕ} {x : V} {a b c d : ℝ}

def square (X : Finset V) (k l : ℕ) (f : Finset V → ℝ) :=
  adj (X.powersetCard l) (adj (X.powersetCard k) f)

def value (n k l j : ℕ) : ℝ :=
  ((n-k-j).choose (l-j):ℝ)*((n-l-j).choose (k-j):ℝ)

lemma vanish_map (l : ℕ) (hv : Vanish X k j f) (hj : j ≤ l) :
    Vanish X l j (adj (X.powersetCard k) f) := by
  intro I hs hi
  rw [moment_rect k hs (by omega),hv.adj_value hs hi.le,hv I hs hi,mul_zero,mul_zero]

lemma square_step (hv : Vanish X k j f) (hk : j ≤ k) (hl : j ≤ l) :
    Vanish X k (j+1) (fun A => square X k l f A-value X.card k l j*f A) := by
  intro I hs hi
  have e : moment (X.powersetCard k) (square X k l f) I =
      value X.card k l j*moment (X.powersetCard k) f I := by
    rw [square,moment_rect _ hs (by omega),(vanish_map l hv hl).adj_value hs (by omega),
      moment_rect _ hs (by omega),hv.adj_value hs (by omega)]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
    · rw [h,value]
      have hg : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
      linear_combination ((X.card-k-j).choose (l-j):ℝ)*((X.card-l-j).choose (k-j):ℝ)*
        moment (X.powersetCard k) f I * hg
    rw [hv I hs h]
    ring
  unfold moment at *
  rw [sum_sub_distrib,← mul_sum,e,sub_self]

lemma square_adj (X : Finset V) (k l : ℕ) (f g : Finset V → ℝ) :
    dot (X.powersetCard k) (square X k l f) g =
      dot (X.powersetCard l) (adj (X.powersetCard k) f) (adj (X.powersetCard k) g) := by
  rw [square,← transpose]

end Furedi.Spectral.Rect
