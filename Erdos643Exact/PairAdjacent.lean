module

public import Erdos643Exact.PairTwo

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Assemble the adjacent-cover and triangle cases. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {r : ℝ} {K G : Finset (Finset V)}

structure FourJoint (a t r : ℝ) : Prop where
  nonneg : 0 ≤ r
  side : 6*r+6/(t*a) ≤ 1
  double : 2*r+16/(t*a) ≤ 1
  isolated : 16/(t*a)+64/a^2 ≤ 1
  large : 21 ≤ a

lemma pair_adjacent (hs : Valid X 4 F W a t) (hp : PairValid X F W r)
    (hi : Meeting (common X 4 F y z))
    (hj : Cover (common X 4 F y z) i j) (hl : Cover (common X 4 F y z) i l)
    (hne : j ≠ l) (h : FourJoint a t r)
    (lim : ∀ T : Finset V, T.card = 3 → (through (common X 4 F y z) T).card ≤ 1) :
    (∑ w ∈ X, joint X 4 F W w y z) ≤ 1 := by
  have ha := hs.ha
  have ht := hs.ht
  have hr := h.nonneg
  by_cases e : Cover (common X 4 F y z) j l
  · apply (pair_triangle hs hr hp hj hl e).trans
    exact max_le le_rfl ((le_add_of_nonneg_right (by positivity : 0 ≤ 6/(t*a))).trans h.side)
  have g := cover_trim (k := 4) (filter_subset ..) hi lim hj hl hne e
  let G := outside (common X 4 F y z) i
  rcases G.eq_empty_or_nonempty with ee|⟨T,hT⟩
  · apply singleton_joint (by decide) hs (i := i)
    intro A hA
    by_contra! f
    exact notMem_empty A (ee ▸ (show A ∈ G from mem_outside.mpr ⟨hA,f.1⟩))
  rcases le_or_gt G.card 1 with h₁|h₁
  · apply (pair_out hs hj hl hne (by positivity : 0 ≤ 6*r)
      (fun hw => pair_one hs hr hp hi hw hT)).trans
    apply le_trans _ h.side
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by positivity)
    change 6*(G.card:ℝ) ≤ 6
    exact mul_le_of_le_one_right (by norm_num) (by exact_mod_cast h₁)
  apply (pair_out hs hj hl hne (by positivity : 0 ≤ 2*r+4/(t*a))
    (fun hw => pair_two hs hr hp hi hw hj hl hne h₁)).trans
  apply le_trans _ h.double
  rw [add_assoc,← add_div]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  have g' : (G.card : ℝ) ≤ 2 := Nat.cast_le.mpr (show G.card ≤ 2 from g) |>.trans_eq (by norm_num)
  change 4+6*(G.card:ℝ) ≤ 16
  linarith only [g']

end Weighted
end Furedi.Small
