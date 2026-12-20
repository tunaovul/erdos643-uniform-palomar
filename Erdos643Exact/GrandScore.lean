module

public import Erdos643Exact.WeightChoice

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The global score budget from per-column loss bounds. -/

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

variable {a t r L J A R b : ℝ}

def budgetScore (n : ℕ) (s J : ℝ) :=
  s*((n.choose 2:ℝ)*(n-2).choose 2/(2*J/s)+(2*J/s)*(n:ℝ)*(n-1:ℕ))

lemma grand_score (hs : 0 < s) (hj : 0 < J) (ha : 0 < a) (ht : 0 < t)
    (he : FourJoint a t r) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (symm : ∀ i j, f i j = f j i)
    (h : ∀ i ∈ X, ∀ j ∈ X.erase i, Affordable (col X 4 F i j) a t r s J (f i j)) :
    s*(12*F.card)-across X f ≤ budgetScore X.card s J := by
  classical
  let g := fun i j => if i = j then (0:ℝ) else f i j
  let W := fun i j => selectWeight (col X 4 F i j) a t r s J (g i j)
  have ok (i j : V) (hij : i ∈ X) (hji : j ∈ X) :
      Works (col X 4 F i j) a t r s J (g i j) (W i j) := by
    apply chosen
    unfold g
    split
    · subst j
      rw [show col X 4 F i i = ∅ by simp [col]]
      exact empty_weight ha he.nonneg
    · exact h _ hij _ (mem_erase.mpr ⟨Ne.symm ‹_›,hji⟩)
  let Z := fun i j => if i ∈ X ∧ j ∈ X then W i j else a
  have ok' (i j : V) : ∃ d, Works (col X 4 F i j) a t r s J d (Z i j) := by
    unfold Z
    split
    · rename_i hij
      exact ⟨_,ok i j hij.1 hij.2⟩
    rename_i hij
    have e : col X 4 F i j = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      have p := (mem_powersetCard.mp (hu (col_union hT).2)).1
      exact hij ⟨p (by simp),p (by simp)⟩
    rw [e]
    refine ⟨0,le_rfl,?_,?_,?_,?_⟩
    · simpa [pairs] using sq_nonneg a
    · intro l; simpa [degree] using ha.le
    · intro l m _; simpa [degree] using mul_nonneg he.nonneg (sq_nonneg a)
    simp [Weighted.score,pairs]
  have hv : Weighted.Valid X 4 F Z a t := by
    refine ⟨?_,ha,ht,fun i j => (ok' i j).choose_spec.base,
      fun i j => (ok' i j).choose_spec.square,fun i j => (ok' i j).choose_spec.linear⟩
    intro i j
    simp only [Z,W,g,and_comm (a := i ∈ X),col_comm X 4 F i j,eq_comm (a := i) (b := j),symm i j]
  have hp : PairValid X F Z r := fun i j => (ok' i j).choose_spec.product
  have upper := score_upper (by decide) hf hv (by positivity : 0 < 2*J/s)
    (fun _ _ h => joint_four hv hp he hf h)
  apply le_trans _ ((mul_le_mul_of_nonneg_left upper hs.le).trans_eq (by
    unfold budgetScore
    norm_num only [show 4-2=2 by decide]
    ring))
  have e : across X f = ∑ i ∈ X, ∑ j ∈ X, g i j := by
    rw [across_full]
    have eq : ∑ i ∈ X, g i i = 0 := sum_eq_zero fun _ _ => ite_eq_left rfl
    rw [eq,zero_add]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
      (ite_eq_right (Ne.symm (mem_erase.mp hj).1)).symm
  have d : 12*(F.card:ℝ) = ∑ i ∈ X, ∑ j ∈ X, colSize X F i j := by
    rw [across_full,across_size hu]
    simp [colSize,col]
  rw [d,e]
  simp_rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj' => ?_
  unfold Z
  rw [ite_eq_left ⟨hi,hj'⟩]
  exact (ok i j hi hj').cost

end Four
end Furedi.Small
