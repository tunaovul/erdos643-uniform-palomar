module

public import Erdos643Exact.FourSeventeen

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Moments of the rectangular disjointness operator. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral.Rect
variable {V : Type*} [DecidableEq V] {X A I : Finset V} {F H S T : Finset (Finset V)}
    {f g : Finset V → ℝ} {k l i j n : ℕ} {x : V} {a b c d : ℝ}

lemma transpose (S T : Finset (Finset V)) (f g : Finset V → ℝ) :
    dot T f (adj S g) = dot S (adj T f) g := by
  unfold dot adj
  simp_rw [sum_filter, mul_sum, sum_mul, mul_ite_zero, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by simp [disjoint_comm]

lemma supersets (hI : I ⊆ X) (hi : I.card ≤ l)
    (ha : A ∈ X.powersetCard k) (hd : Disjoint I A) :
    ((through (X.powersetCard l) I).filter (Disjoint A)).card =
      (X.card-k-I.card).choose (l-I.card) := by
  obtain ⟨sa, ca⟩ := mem_powersetCard.mp ha
  have hs : I ⊆ X \ A := fun p hp => mem_sdiff.mpr ⟨hI hp, disjoint_left.mp hd hp⟩
  have eq : (through (X.powersetCard l) I).filter (Disjoint A) =
      through ((X \ A).powersetCard l) I := by
    ext B
    simp only [mem_filter, mem_through, mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨sb, cb⟩, ib⟩, d⟩
      exact ⟨⟨fun p hp => mem_sdiff.mpr ⟨sb hp, disjoint_left.mp d.symm hp⟩, cb⟩, ib⟩
    · rintro ⟨⟨sb, cb⟩, ib⟩
      exact ⟨⟨⟨sb.trans sdiff_subset, cb⟩, ib⟩, disjoint_left.mpr fun p hp h =>
        (mem_sdiff.mp (sb h)).2 hp⟩
  rw [eq, through, card_filter_powersetCard_subset I _ l hs hi, card_sdiff_of_subset sa, ca]

lemma moment_rect (k : ℕ) (hI : I ⊆ X) (hi : I.card ≤ l) :
    moment (X.powersetCard l) (adj (X.powersetCard k) f) I =
      ((X.card-k-I.card).choose (l-I.card) : ℝ) * adj (X.powersetCard k) f I := by
  have e : moment (X.powersetCard l) (adj (X.powersetCard k) f) I =
      ∑ B ∈ X.powersetCard k, ((through (X.powersetCard l) I).filter (Disjoint B)).card * f B := by
    unfold moment adj
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun A _ => by simp [disjoint_comm]
  rw [e,adj,sum_filter,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  by_cases hd : Disjoint I A
  · rw [ite_eq_left hd,supersets hI hi ha hd]
  · have he : (through (X.powersetCard l) I).filter (Disjoint A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨hb,d⟩ := mem_filter.mp hb
      exact hd (disjoint_of_subset_left (mem_through.mp hb).2 d.symm)
    simp [he,hd]

end Furedi.Spectral.Rect
