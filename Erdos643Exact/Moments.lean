module

public import Erdos643Exact.Unions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The action of the disjointness operator on sums over supersets (PROOF.md §4). -/

@[expose] public section

open Finset

namespace Furedi

variable {V : Type*} [DecidableEq V] {X I A : Finset V} {S : Finset (Finset V)}
    {f g : Finset V → ℝ} {k j : ℕ}

def dot (S : Finset (Finset V)) (f g : Finset V → ℝ) := ∑ A ∈ S, f A * g A

def adj (S : Finset (Finset V)) (f : Finset V → ℝ) (A : Finset V) :=
  ∑ B ∈ S with Disjoint A B, f B

def moment (S : Finset (Finset V)) (f : Finset V → ℝ) (I : Finset V) :=
  ∑ A ∈ through S I, f A

def Vanish (X : Finset V) (k j : ℕ) (f : Finset V → ℝ) :=
  ∀ I ⊆ X, I.card < j → moment (X.powersetCard k) f I = 0

def eigen (n k j : ℕ) : ℝ :=
  (-1 : ℝ)^j * ((n-k-j).choose (n-2*k) : ℝ)

omit [DecidableEq V] in
lemma dot_comm (S : Finset (Finset V)) (f g : Finset V → ℝ) : dot S f g = dot S g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_adj (S : Finset (Finset V)) (f g : Finset V → ℝ) :
    dot S f (adj S g) = dot S (adj S f) g := by
  unfold dot adj
  simp_rw [sum_filter, mul_sum, sum_mul, mul_ite_zero, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by simp [disjoint_comm]

lemma disjoint_filter (S : Finset (Finset V)) (I : Finset V) :
    S.filter (Disjoint I) = S.filter (fun B => Disjoint B I) := by
  ext B
  simp [disjoint_comm]

lemma moment_adj_sum (S : Finset (Finset V)) (f : Finset V → ℝ) (I : Finset V) :
    moment S (adj S f) I =
      ∑ B ∈ S, ((through S I).filter (Disjoint B)).card * f B := by
  unfold moment adj
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun A _ => by simp [disjoint_comm]

lemma disjoint_supersets (hn : 2*k ≤ X.card) (hI : I ⊆ X) (hi : I.card ≤ k)
    (ha : A ∈ X.powersetCard k) (hd : Disjoint I A) :
    ((through (X.powersetCard k) I).filter (Disjoint A)).card =
      (X.card-k-I.card).choose (X.card-2*k) := by
  obtain ⟨sa, ca⟩ := mem_powersetCard.mp ha
  have hs : I ⊆ X \ A := fun p hp => mem_sdiff.mpr ⟨hI hp, disjoint_left.mp hd hp⟩
  have eq : (through (X.powersetCard k) I).filter (Disjoint A) =
      through ((X \ A).powersetCard k) I := by
    ext B
    simp only [mem_filter, mem_through, mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨sb, cb⟩, ib⟩, d⟩
      exact ⟨⟨fun p hp => mem_sdiff.mpr ⟨sb hp, disjoint_left.mp d.symm hp⟩, cb⟩, ib⟩
    · rintro ⟨⟨sb, cb⟩, ib⟩
      exact ⟨⟨⟨sb.trans sdiff_subset, cb⟩, ib⟩, disjoint_left.mpr fun p hp h =>
        (mem_sdiff.mp (sb h)).2 hp⟩
  rw [eq, through, card_filter_powersetCard_subset I _ k hs hi, card_sdiff_of_subset sa, ca]
  exact Nat.choose_symm_of_eq_add (by omega)

lemma moment_adj_disjoint (hn : 2*k ≤ X.card) (hI : I ⊆ X) (hi : I.card ≤ k) :
    moment (X.powersetCard k) (adj (X.powersetCard k) f) I =
      ((X.card-k-I.card).choose (X.card-2*k) : ℝ) * adj (X.powersetCard k) f I := by
  rw [moment_adj_sum, adj, sum_filter, mul_sum]
  refine sum_congr rfl fun A ha => ?_
  by_cases hd : Disjoint I A
  · rw [ite_eq_left hd, disjoint_supersets hn hI hi ha hd]
  · have he : (through (X.powersetCard k) I).filter (Disjoint A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hb
      obtain ⟨hb, d⟩ := mem_filter.mp hb
      exact hd (disjoint_of_subset_left (mem_through.mp hb).2 d.symm)
    simp [he, hd]

/-- Inclusion-exclusion, expressed in the dual form for moments. -/
lemma adj_moments (S : Finset (Finset V)) (f : Finset V → ℝ) (I : Finset V) :
    adj S f I = ∑ J ∈ I.powerset, (-1 : ℝ)^J.card * moment S f J := by
  unfold moment through adj
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have he : I.powerset.filter (· ⊆ A) = (I ∩ A).powerset := by
    ext J
    simp [subset_inter_iff]
  have hsum : (∑ J ∈ (I ∩ A).powerset, (-1 : ℝ)^J.card) =
      if I ∩ A = ∅ then 1 else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := I ∩ A))
  simp_rw [mul_ite_zero]
  rw [← sum_filter, he, ← sum_mul, hsum]
  simp [disjoint_iff_inter_eq_empty]

lemma Vanish.adj_value (hv : Vanish X k j f) (hI : I ⊆ X) (hi : I.card ≤ j) :
    adj (X.powersetCard k) f I = (-1 : ℝ)^I.card * moment (X.powersetCard k) f I := by
  rw [adj_moments, sum_eq_single_of_mem I (mem_powerset.mpr (Subset.refl _))]
  intro J hj ne
  have hs := mem_powerset.mp hj
  have hlt : J.card < I.card :=
    lt_of_not_ge fun h => ne (eq_of_subset_of_card_le hs h)
  rw [hv J (hs.trans hI) (hlt.trans_le hi), mul_zero]

lemma Vanish.moment_adj (hv : Vanish X k j f) (hn : 2*k ≤ X.card) (hj : j ≤ k)
    (hI : I ⊆ X) (hi : I.card ≤ j) :
    moment (X.powersetCard k) (adj (X.powersetCard k) f) I =
      eigen X.card k j * moment (X.powersetCard k) f I := by
  rw [moment_adj_disjoint hn hI (hi.trans hj), hv.adj_value hI hi]
  rcases hi.eq_or_lt with he|hl
  · rw [he, eigen]; ring
  · rw [hv I hI hl]; ring

lemma Vanish.step (hv : Vanish X k j f) (hn : 2*k ≤ X.card) (hj : j ≤ k) :
    Vanish X k (j+1) (fun A => adj (X.powersetCard k) f A - eigen X.card k j * f A) := by
  intro I hI hi
  have e := hv.moment_adj hn hj hI (Nat.le_of_lt_succ hi)
  unfold moment at *
  rw [sum_sub_distrib, ← mul_sum, e, sub_self]

lemma Vanish.zero (hv : Vanish X k (k+1) f) (ha : A ∈ X.powersetCard k) : f A = 0 := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ha
  have e := hv A hs (by omega)
  have ht : through (X.powersetCard k) A = {A} := by
    ext B
    rw [mem_through, mem_singleton]
    constructor
    · rintro ⟨hb, h⟩
      exact (eq_of_subset_of_card_le h (by rw [hc, (mem_powersetCard.mp hb).2])).symm
    · rintro rfl
      exact ⟨ha, Subset.refl _⟩
  simpa [moment, ht] using e

end Furedi
