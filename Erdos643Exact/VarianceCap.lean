module

public import Erdos643Exact.Ge6

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Keep the largest summand when passing from degree variance to an outside bound. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

def budget (n k : ℕ) : ℝ :=
  k*M n k - n*(M n k - (bound (n-1) k:ℝ))

def secondMin (n k : ℕ) : ℝ :=
  B n k * (Lambda n k - E n k) + n*(budget n k/n)^2

lemma top_variance {f : V → ℝ} (hx : x ∈ X) (hp : ∀ i ∈ X, 0 ≤ f i)
    (hm : ∀ i ∈ X, f i ≤ f x) (he : ∑ i ∈ X, f i = s) :
    (∑ i ∈ X, f i^2) ≤ f x*s ∧ (∑ i ∈ X, f i^2) ≤ f x^2+(s-f x)^2 := by
  constructor
  · rw [← he,mul_sum]
    exact sum_le_sum fun i hi => by rw [sq]; exact mul_le_mul_of_nonneg_right (hm i hi) (hp i hi)
  have h : (∑ i ∈ X.erase x, f i) = s-f x := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ hx,he]
  rw [← sum_erase_add _ _ hx,add_comm,← h]
  apply add_le_add le_rfl
  rw [sq,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (hp i (mem_of_mem_erase hi))
  exact single_le_sum (fun j hj => hp j (mem_of_mem_erase hj)) hi

lemma variance_cap (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : MaxDegree F X x) :
    let a := (bound (X.card-1) k:ℝ) - (outside F x).card
    let T := budget X.card k
    secondMin X.card k ≤ a*T ∧ secondMin X.card k ≤ a^2+(T-a)^2 := by
  let f := fun i => degree F i - (M X.card k - (bound (X.card-1) k:ℝ))
  have he : (F.card:ℝ) = M X.card k := by rw [M,hc]
  have p (i : V) (h : i ∈ X) : f i = (bound (X.card-1) k:ℝ) - (outside F i).card := by
    unfold f
    linarith only [he,degree_outside F i]
  have hp : ∀ i ∈ X, 0 ≤ f i := by
    intro i h
    rw [p i h,sub_nonneg]
    have g := hi i h _ (outside_sub hu) (hf.mono (filter_subset _ _))
    rw [card_erase_of_mem h] at g
    exact_mod_cast g
  have eq : ∑ i ∈ X, f i = budget X.card k := by
    unfold f
    rw [sum_sub_distrib,degree_sum hu,he,sum_const,nsmul_eq_mul,budget]
  obtain ⟨a,b⟩ := top_variance hx hp (fun i h => sub_le_sub (hm i h) le_rfl) eq
  rw [p x hx] at a b
  suffices g : secondMin X.card k ≤ ∑ i ∈ X, f i^2 from ⟨g.trans a,g.trans b⟩
  have hn' : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  let r := budget X.card k / X.card
  have e (i : V) : f i^2 = (offset X k F i)^2+2*r*offset X k F i+r^2 := by
    have hh : f i = offset X k F i + r := by
      unfold f r budget offset
      rw [he]
      field_simp
      ring
    rw [hh]; ring
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,offset_sum (by omega) hu,
    variance (by omega) (by omega) hu,sum_const,nsmul_eq_mul,he]
  unfold secondMin Lambda r
  linarith only [mul_le_mul_of_nonneg_left (delta_le_E hk hn hu hf hc)
    (B_pos (show k+1 ≤ X.card by omega)).le]

end Furedi.Small
