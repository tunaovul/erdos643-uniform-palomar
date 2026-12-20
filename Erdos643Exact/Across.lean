module

public import Erdos643Exact.GraphLoss

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sums over ordered pairs of distinct vertices. -/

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

def across (Y : Finset V) (f : V → V → ℝ) :=
  ∑ y ∈ Y, ∑ z ∈ Y.erase y, f y z

lemma across_mono (h : ∀ y ∈ Y, ∀ z ∈ Y.erase y, f y z ≤ g y z) :
    across Y f ≤ across Y g :=
  sum_le_sum fun y hy => sum_le_sum fun z hz => h y hy z hz

lemma across_const (Y : Finset V) (c : ℝ) :
    across Y (fun _ _ => c) = Y.card*((Y.card-1:ℕ):ℝ)*c := by
  unfold across
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro y hy
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hy]

lemma across_add (Y : Finset V) (f g : V → V → ℝ) :
    across Y (fun i j => f i j + g i j) = across Y f + across Y g := by
  simp only [across,sum_add_distrib]

lemma across_sub (Y : Finset V) (f g : V → V → ℝ) :
    across Y (fun i j => f i j - g i j) = across Y f - across Y g := by
  simp only [across,sum_sub_distrib]

lemma across_mul (Y : Finset V) (c : ℝ) (f : V → V → ℝ) :
    across Y (fun i j => c * f i j) = c * across Y f := by
  simp only [across,mul_sum]

lemma across_full (Y : Finset V) (f : V → V → ℝ) :
    (∑ y ∈ Y, ∑ z ∈ Y, f y z) = (∑ y ∈ Y, f y y) + across Y f := by
  unfold across
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y hy => (add_sum_erase _ _ hy).symm

lemma across_swap (Y : Finset V) (f : V → V → ℝ) :
    across Y (fun i j => f j i) = across Y f := by
  apply add_left_cancel (a := ∑ y ∈ Y, f y y)
  rw [← across_full Y f,← across_full Y (fun i j => f j i),sum_comm]

lemma across_erase (hx : x ∈ X) (f : V → V → ℝ) :
    across X f = (∑ y ∈ X.erase x, f x y) + (∑ y ∈ X.erase x, f y x) +
      across (X.erase x) f := by
  have e := across_full X f
  rw [← add_sum_erase _ _ hx,← add_sum_erase X (f x) hx,
    ← add_sum_erase X (fun y => f y y) hx] at e
  have g : (∑ y ∈ X.erase x, ∑ z ∈ X, f y z) =
      (∑ y ∈ X.erase x, f y x) + (∑ y ∈ X.erase x, ∑ z ∈ X.erase x, f y z) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => (add_sum_erase _ _ hx).symm
  rw [g,across_full (X.erase x) f] at e
  linarith only [e]

lemma across_left (Y : Finset V) (b : V → ℝ) :
    across Y (fun i _ => b i) = ((Y.card-1:ℕ):ℝ) * ∑ i ∈ Y, b i := by
  unfold across
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi]

end Four
end Furedi.Small
