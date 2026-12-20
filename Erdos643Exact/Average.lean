module

public import Erdos643Exact.Distance
public import Mathlib.Algebra.Order.Chebyshev

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lower bounds on maximum intersections. Integer balancing (5.4) and
the Cauchy–Schwarz estimate for §§5–7. -/

@[expose] public section

open Finset
namespace Furedi

variable {V : Type*} [DecidableEq V] {X : Finset V} {F H : Finset (Finset V)}
    {k i h z : ℕ} {x : V}

def deg (H : Finset (Finset V)) (x : V) := (H.filter (x ∈ ·)).card

lemma sum_degrees (hu : H ⊆ X.powersetCard k) :
    ∑ p ∈ X, deg H p = H.card * k := by
  have h := Spectral.degree_sum hu
  unfold Spectral.degree at h
  rw [Nat.mul_comm]
  unfold deg
  exact_mod_cast h

lemma sum_intersections (hu : H ⊆ X.powersetCard k) :
    (∑ A ∈ H, ∑ T ∈ H, (A ∩ T).card) = ∑ p ∈ X, (deg H p)^2 := by
  have pairs : ∀ A : Finset V, ∑ T ∈ H, (A ∩ T).card = ∑ p ∈ A, deg H p := by
    intro A
    have h := Spectral.sum_inter_card H A
    unfold Spectral.degree at h
    unfold deg
    exact_mod_cast h
  simp_rw [pairs]
  have h : ∀ A ∈ H, ∑ p ∈ A, deg H p = ∑ p ∈ X, if p ∈ A then deg H p else 0 := by
    intro A ha
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp (hu ha)).1]
  rw [sum_congr rfl h, sum_comm]
  exact sum_congr rfl fun p _ => by rw [← sum_filter, sum_const, smul_eq_mul, sq]; rfl

lemma SmallInter.sum_sq (hu : H ⊆ X.powersetCard k) (hi : SmallInter H i) :
    ∑ p ∈ X, (deg H p)^2 ≤ H.card * (k + (H.card - 1) * i) := by
  rw [← sum_intersections hu]
  apply sum_le_card_nsmul
  intro A ha
  rw [← add_sum_erase _ _ ha, inter_self, (mem_powersetCard.mp (hu ha)).2]
  apply Nat.add_le_add_left
  rw [← card_erase_of_mem ha]
  exact sum_le_card_nsmul _ _ _ fun T ht =>
    hi ha (mem_of_mem_erase ht) (mem_erase.mp ht).1.symm

lemma SmallInter.cauchy (hu : H ⊆ X.powersetCard k) (hi : SmallInter H i) :
    (H.card * k)^2 ≤ X.card * (H.card * (k + (H.card - 1) * i)) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (hi.sum_sq hu))
  rw [← sum_degrees hu]
  exact_mod_cast sq_sum_le_card_mul_sum_sq (s := X) (f := deg H)

/-- Least possible sum of choose(d,2) for v boxes containing a objects. -/
def balanced (a v : ℕ) := v * (a/v).choose 2 + a % v * (a/v)

lemma choose_two_double (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  have e := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at e
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.succ_sub_one] at e
    linarith

lemma balanced_eq (a v : ℕ) :
    2 * balanced a v + a + v * (a/v) * (a/v + 1) = (2*(a/v)+1)*a := by
  unfold balanced
  have h := Nat.div_add_mod a v
  linarith only [congrArg (fun t => v*t) (choose_two_double (a/v)),
    congrArg (fun t => 2*(a/v)*t) h]

lemma integer_square (a d : ℕ) : (2*d+1)*a ≤ a^2 + d*(d+1) := by
  rcases le_or_gt a d with h|h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr]
    nlinarith
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ a by omega)
    rw [hr]
    nlinarith

omit [DecidableEq V] in
lemma balanced_le (X : Finset V) (f : V → ℕ) :
    2 * balanced (∑ p ∈ X, f p) X.card + (∑ p ∈ X, f p) ≤ ∑ p ∈ X, (f p)^2 := by
  let d := (∑ p ∈ X, f p) / X.card
  have h := sum_le_sum (s := X) (fun p _ => integer_square (f p) d)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← Nat.mul_assoc X.card d] at h
  unfold d at h
  rw [← balanced_eq] at h
  exact Nat.le_of_add_le_add_right h

lemma SmallInter.balanced_bound (hu : H ⊆ X.powersetCard k) (hi : SmallInter H i) :
    balanced (H.card*k) X.card ≤ H.card.choose 2 * i := by
  have h := (balanced_le X (deg H)).trans (hi.sum_sq hu)
  rw [sum_degrees hu] at h
  have e : 2 * H.card.choose 2 = H.card * (H.card-1) := by
    rw [Nat.mul_comm]
    simpa using Nat.choose_succ_right_eq H.card 1
  linarith only [h, congrArg (fun t => t*i) e]

/-- Equation (5.4) in a division-free form. To force intersection at least h,
check that (h−1) times the number of pairs is too small. -/
lemma outside_balanced (hk : 0 < k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hz : z ≤ (outside F x).card) (hh : 1 ≤ h)
    (ht : z.choose 2 * (h-1) < balanced (z*k) (X.card-1)) :
    weight (X.card-2*k) h + (X.card-1)/k ≤ (outside F x).card := by
  obtain ⟨H,hs,cs⟩ := exists_subset_card_eq hz
  have hn' : ¬ SmallInter H (h-1) := by
    intro h'
    have e := h'.balanced_bound (hs.trans (outside_sub hu))
    rw [cs, card_erase_of_mem hx] at e
    exact ht.not_ge e
  unfold SmallInter at hn'
  push Not at hn'
  obtain ⟨A,T,ha,ht',hne,hi⟩ := hn'
  have hw := weight_le_missing hn hx hu hf (hs ha) (hs ht') hne rfl (by omega)
  rw [outside_eq hk hx hu hc]
  exact Nat.add_le_add_right ((weight_mono _ (by omega)).trans hw) _

end Furedi
