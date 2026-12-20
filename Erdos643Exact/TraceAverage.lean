module

public import Erdos643Exact.DenseTriple

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Average extension and extra degree counts through a prescribed set. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B T D W : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V} {a : ℝ}

def traces (X : Finset V) (k : ℕ) (D : Finset V) :=
  through (X.powersetCard (k-1)) D

lemma trace_average (hu : F ⊆ X.powersetCard k) (hk : 1 ≤ k) (D : Finset V) :
    ∑ T ∈ traces X k D, (through F T).card = (through F D).card * (k-D.card) := by
  have e : ∀ T ∈ traces X k D, through F T = through (through F D) T := by
    intro T ht
    ext A
    simp only [mem_through]
    exact ⟨fun h => ⟨⟨h.1,(mem_through.mp ht).2.trans h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [sum_congr rfl (show ∀ T ∈ traces X k D, (through F T).card =
    (through (through F D) T).card from fun T ht => congrArg card (e T ht))]
  have h : (∑ T ∈ traces X k D, (through (through F D) T).card) =
      ∑ A ∈ through F D, ((traces X k D).filter (· ⊆ A)).card := by
    simp_rw [through,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    by_cases ha : D ⊆ A <;> simp [ha]
  rw [h]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨ha,da⟩ := mem_through.mp ha
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu ha)
  have e : ((traces X k D).filter (· ⊆ A)) = through (A.powersetCard (k-1)) D := by
    ext T
    simp only [mem_filter,traces,mem_through,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1.trans sa,h.1.2⟩,h.2⟩,h.1.1⟩⟩
  rw [e]
  by_cases hd : D.card ≤ k-1
  · rw [through,card_filter_powersetCard_subset _ _ _ da hd,ca,
      Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
  have h₀ : through (A.powersetCard (k-1)) D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    exact hd ((card_le_card (mem_through.mp ht).2).trans_eq
      (mem_powersetCard.mp (mem_through.mp ht).1).2)
  rw [h₀,card_empty]; omega

lemma average_dense (hu : F ⊆ X.powersetCard k) (hk : 1 ≤ k)
    (hd : Dense X k F D a) :
    a * ((X.card-(k-1):ℕ):ℝ) * (traces X k D).card ≤
      ∑ T ∈ traces X k D, ((through F T).card : ℝ) := by
  have e := trace_average (F := X.powersetCard k) (Subset.refl _) hk D
  have h : ∀ T ∈ traces X k D, (through (X.powersetCard k) T).card = X.card-(k-1) := by
    intro T ht
    obtain ⟨st,ct⟩ := mem_powersetCard.mp (mem_through.mp ht).1
    rw [through,card_filter_powersetCard_subset _ _ _ st (by omega),ct,
      show k-(k-1)=1 by omega,Nat.choose_one_right]
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm] at e
  simp_rw [← Nat.cast_sum]
  rw [trace_average hu hk D,mul_assoc,← Nat.cast_mul,e,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)

lemma traces_at (hs : D ⊆ X) (hd : D.card ≤ k-1) (hx : x ∈ X) :
    ((traces X k D).filter (fun T => x ∈ T \ D)).card * (X.card-D.card) ≤
      (traces X k D).card * k := by
  by_cases e : x ∈ D
  · simp [e]
  by_cases h : D.card = k-1
  · have eq : ((traces X k D).filter fun T => x ∈ T \ D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨ht,xt⟩ := mem_filter.mp ht
      obtain ⟨ht,dt⟩ := mem_through.mp ht
      have eq := eq_of_subset_of_card_le dt ((mem_powersetCard.mp ht).2.trans h.symm).le
      exact e (eq.symm ▸ (mem_sdiff.mp xt).1)
    rw [eq]; simp
  have eq : ((traces X k D).filter fun T => x ∈ T \ D) = traces X k (insert x D) := by
    ext
    simp only [traces,mem_filter,mem_sdiff,mem_through,insert_subset_iff,e,not_false_eq_true]
    tauto
  have h₁ := card_le_card hs
  have h₂ := card_le_card (insert_subset hx hs)
  rw [card_insert_of_notMem e] at h₂
  rw [eq,traces,traces,through,through,
    card_filter_powersetCard_subset _ _ _ (insert_subset hx hs)
      (by rw [card_insert_of_notMem e]; omega),
    card_filter_powersetCard_subset _ _ _ hs hd,card_insert_of_notMem e,mul_comm]
  have g := Nat.add_one_mul_choose_eq (X.card-(D.card+1)) (k-1-(D.card+1))
  rw [show X.card-(D.card+1)+1=X.card-D.card by omega,
    show k-1-(D.card+1)+1=k-1-D.card by omega] at g
  rw [g]
  gcongr
  omega

end Furedi.Columns
