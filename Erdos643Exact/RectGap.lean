module

public import Erdos643Exact.RectSquare

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The second singular value squared of disjointness between triples and four-sets. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral.Rect
variable {V : Type*} [DecidableEq V] {X A I : Finset V} {F H S T : Finset (Finset V)}
    {f g : Finset V → ℝ} {k l i j n : ℕ} {x : V} {a b c d : ℝ}

def first (n : ℕ) := value n 3 4 1
def second (n : ℕ) := value n 3 4 2

lemma decreasing (hn : 9 ≤ n) : value n 3 4 3 < second n := by
  have e : (n-4-2).choose 1 < (n-4-2).choose 1 * (n-3-2).choose 2 := by
    apply lt_mul_of_one_lt_right (by rw [Nat.choose_one_right]; omega)
    exact lt_of_lt_of_le (by decide : 1 < (4:ℕ).choose 2) (Nat.choose_le_choose _ (by omega))
  unfold second value
  norm_num only [show 4-3=1 by decide,show 3-3=0 by decide,Nat.choose_zero_right,
    Nat.cast_one,mul_one,show n-3-3=n-4-2 by omega]
  rw [mul_comm]
  exact_mod_cast e

lemma second_bound (hn : 9 ≤ X.card) (hv : Vanish X 3 2 f) :
    dot (X.powersetCard 4) (adj (X.powersetCard 3) f) (adj (X.powersetCard 3) f) ≤
      second X.card * dot (X.powersetCard 3) f f := by
  let T := X.powersetCard 3
  let R := X.powersetCard 4
  let a := second X.card
  let b := value X.card 3 4 3
  let g := fun A => square X 3 4 f A-a*f A
  have hg : Vanish X 3 3 g := square_step hv (by decide) (by decide)
  have he : ∀ A ∈ T, square X 3 4 g A = b*g A := fun A ha =>
    sub_eq_zero.mp ((square_step hg (by decide) (by decide : 3 ≤ 4)).zero ha)
  have d : dot T (square X 3 4 f) g = b*dot T g f := by
    rw [← dot_scale he f]
    unfold T
    rw [square_adj,square_adj,dot_comm]
  have e : dot T g g = (b-a)*dot T g f := by
    change dot T (fun A => square X 3 4 f A-a*f A) g = _
    rw [dot_sub_left,d,dot_scale (S := T) (g := f) (a := a) (fun _ _ => rfl),dot_comm T f g]
    ring
  have p : b-a < 0 := sub_neg.mpr (decreasing hn)
  have c : dot T g f ≤ 0 := nonpos_of_mul_nonneg_right (e ▸ dot_nonneg T g) p
  change dot T (fun A => square X 3 4 f A-a*f A) f ≤ 0 at c
  rw [dot_sub_left,dot_scale (S := T) (g := f) (a := a) (fun _ _ => rfl)] at c
  unfold T at c
  rw [square_adj] at c
  exact sub_nonpos.mp c

end Furedi.Spectral.Rect
