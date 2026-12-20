module

public import Erdos643Exact.Spectral

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Degree differences on the uniform slice (PROOF.md §5.1). -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x y : V}

lemma sum_insert (hk : 1 ≤ k) (hx : x ∈ X) (f : Finset V → ℝ) :
    (∑ Z ∈ (X.erase x).powersetCard (k-1), f (insert x Z)) =
      ∑ A ∈ star X k x, f A := by
  apply sum_bij (fun Z _ => insert x Z)
  · intro Z hz
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hz
    obtain ⟨hs, hn⟩ := subset_erase.mp hs
    exact mem_star.mpr ⟨insert_subset hx hs, by rw [card_insert_of_notMem hn]; omega,
      mem_insert_self ..⟩
  · intro Z hz W hw he
    simpa [(subset_erase.mp (mem_powersetCard.mp hz).1).2,
      (subset_erase.mp (mem_powersetCard.mp hw).1).2] using congrArg (fun A => A.erase x) he
  · intro A ha
    obtain ⟨hs, hc, h⟩ := mem_star.mp ha
    exact ⟨A.erase x, mem_powersetCard.mpr ⟨erase_subset_erase x hs,
      by rw [card_erase_of_mem h, hc]⟩, insert_erase h⟩
  · intros; rfl

lemma sum_star_erase (X : Finset V) (k : ℕ) (x y : V) (f : Finset V → ℝ) :
    (∑ A ∈ star (X.erase y) k x, f A) =
      moment (X.powersetCard k) f {x} - ∑ A ∈ star X k x ∩ star X k y, f A := by
  have he : star (X.erase y) k x = (star X k x).filter (y ∉ ·) := by
    ext A
    simp only [mem_star, subset_erase, mem_filter]
    tauto
  have hi : star X k x ∩ star X k y = (star X k x).filter (y ∈ ·) := by
    ext A
    simp only [mem_star, mem_filter, mem_inter]
    tauto
  rw [he, hi, moment, through_singleton, eq_sub_iff_add_eq, add_comm,
    sum_filter_add_sum_filter_not]

private lemma two_stars (X : Finset V) (k : ℕ) (x y : V) (f : Finset V → ℝ) :
    (∑ A ∈ star (X.erase y) k x, (f A)^2) + (∑ A ∈ star (X.erase x) k y, (f A)^2) ≤
      dot (X.powersetCard k) f f := by
  have hd : Disjoint (star (X.erase y) k x) (star (X.erase x) k y) :=
    disjoint_left.mpr fun A ha hb =>
      (subset_erase.mp (mem_star.mp ha).1).2 (mem_star.mp hb).2.2
  have sub : ∀ i j, star (X.erase i) k j ⊆ X.powersetCard k :=
    fun i j => (filter_subset _ _).trans (powersetCard_mono (erase_subset _ _))
  rw [← sum_union hd, dot]
  simp_rw [sq]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (sub _ _) (sub _ _))
    (fun _ _ _ => mul_self_nonneg _)

/-- One-sided form, to be used with the larger degree first. Cancelling the
linear error uses the zero singleton moments of the residual. -/
lemma coeff_difference (hk : 2 ≤ k) (hn : k+1 ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    let d := coeff X k F x - coeff X k F y
    d ≤ 1 ∧ B X.card k * (d * (1-d)) ≤ 2 * delta X k F := by
  let d := coeff X k F x - coeff X k F y
  let r := residual X k F
  let U := ((X.erase y).erase x).powersetCard (k-1)
  let e := fun Z : Finset V => r (insert x Z) - r (insert y Z)
  have cu : (U.card : ℝ) = B X.card k := by
    unfold U B
    rw [card_powersetCard, card_erase_of_mem (mem_erase.mpr ⟨hne,hx⟩),
      card_erase_of_mem hy, show X.card-1-1 = X.card-2 by omega]
  have su : ∀ f : Finset V → ℝ, (∑ Z ∈ U, f (insert y Z)) =
      ∑ A ∈ star (X.erase x) k y, f A := by
    intro f
    unfold U
    rw [erase_right_comm]
    exact sum_insert (by omega) (mem_erase.mpr ⟨hne.symm,hy⟩) f
  have sv : ∀ f : Finset V → ℝ, (∑ Z ∈ U, f (insert x Z)) =
      ∑ A ∈ star (X.erase y) k x, f A :=
    sum_insert (by omega) (mem_erase.mpr ⟨hne,hx⟩)
  have hv := residual_vanish hk hn hu
  have he : ∑ Z ∈ U, e Z = 0 := by
    unfold e
    rw [sum_sub_distrib, sv, su, sum_star_erase, sum_star_erase, inter_comm,
      show moment (X.powersetCard k) r {x} = 0 from hv _ (by simpa) (by simp),
      show moment (X.powersetCard k) r {y} = 0 from hv _ (by simpa) (by simp), sub_self]
  have he2 : ∑ Z ∈ U, (e Z)^2 ≤ 2 * delta X k F := by
    calc
      _ ≤ ∑ Z ∈ U, 2 * ((r (insert x Z))^2 + (r (insert y Z))^2) := by
        apply sum_le_sum
        intro Z _
        unfold e
        nlinarith [sq_nonneg (r (insert x Z) + r (insert y Z))]
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sv (fun A => (r A)^2), su (fun A => (r A)^2)]
        exact mul_le_mul_of_nonneg_left (two_stars X k x y r) (by norm_num)
  have hp : ∀ Z ∈ U, e Z + d ≤ 1 ∧
      d * (1-d) + (1-2*d) * e Z ≤ (e Z)^2 := by
    intro Z hz
    have hs := (mem_powersetCard.mp hz).1
    obtain ⟨hs, xz⟩ := subset_erase.mp hs
    have yz := (subset_erase.mp hs).2
    have h : e Z + d = ind F (insert x Z) - ind F (insert y Z) := by
      unfold e r d residual centered pointSum
      rw [Finset.sum_insert xz, Finset.sum_insert yz]
      ring
    have h' : e Z + d ≤ 1 ∧ e Z + d ≤ (e Z + d)^2 := by
      rw [h]
      unfold ind
      split_ifs <;> norm_num
    exact ⟨h'.1, by nlinarith only [h'.2]⟩
  change d ≤ 1 ∧ _
  constructor
  · have h : ∑ Z ∈ U, (e Z + d) ≤ ∑ _Z ∈ U, (1 : ℝ) :=
      sum_le_sum fun Z hz => (hp Z hz).1
    rw [sum_add_distrib, he, zero_add, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, cu] at h
    exact le_of_mul_le_mul_left h (B_pos hn)
  · have h : ∑ Z ∈ U, (d*(1-d) + (1-2*d)*e Z) ≤ 2 * delta X k F :=
      (sum_le_sum fun Z hz => (hp Z hz).2).trans he2
    rw [sum_add_distrib, sum_const, ← mul_sum, he, mul_zero, add_zero, nsmul_eq_mul, cu] at h
    exact h

end Furedi.Spectral
