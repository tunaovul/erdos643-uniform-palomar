module

public import Erdos643Exact.MarkedBounds

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Size bounds for an intersecting family of p-sets without a two-point cover. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Columns
variable {V : Type*} [DecidableEq V] {X T : Finset V} {H : Finset (Finset V)}
    {p r d k : ℕ}

def Meeting (H : Finset (Finset V)) := ∀ A ∈ H, ∀ B ∈ H, (A ∩ B).Nonempty

def Cover (H : Finset (Finset V)) (i j : V) := ∀ A ∈ H, i ∈ A ∨ j ∈ A

lemma through_size (hu : H ⊆ X.powersetCard p) (hT : T.card = r) (hr : r ≤ p) :
    (through H T).card ≤ (X.card-r).choose (p-r) := by
  by_cases h : T ⊆ X
  · apply le_trans (card_le_card (filter_subset_filter (T ⊆ ·) hu))
    rw [card_filter_powersetCard_subset _ _ _ h (by omega),hT]
  have e : through H T = ∅ := eq_empty_of_forall_notMem fun A hA =>
    h ((mem_through.mp hA).2.trans (mem_powersetCard.mp (hu (mem_through.mp hA).1)).1)
  simp [e]

lemma meeting_step (hu : H ⊆ X.powersetCard p) (hi : Meeting H)
    (ha : ∃ Z ∈ H, Disjoint T Z)
    (hd : ∀ i ∉ T, (through H (insert i T)).card ≤ d) :
    (through H T).card ≤ p*d := by
  obtain ⟨Z,hz,he⟩ := ha
  have cz := (mem_powersetCard.mp (hu hz)).2
  refine (meet_bound (Z := Z) (fun A h => hi Z hz A (mem_through.mp h).1) ?_).trans_eq
    (by rw [cz])
  intro i hii
  apply le_trans _ (hd i (disjoint_right.mp he hii))
  exact card_le_card fun A ha => mem_through.mpr ⟨(mem_through.mp (mem_filter.mp ha).1).1,
    insert_subset (mem_filter.mp ha).2 (mem_through.mp (mem_filter.mp ha).1).2⟩

lemma branching (hu : H ⊆ X.powersetCard p) (hi : Meeting H) (hr : r ≤ p)
    (ha : ∀ T : Finset V, T.card < r → ∃ Z ∈ H, Disjoint T Z)
    (hT : T.card ≤ r) :
    (through H T).card ≤ p^(r-T.card)*(X.card-r).choose (p-r) := by
  generalize he : r-T.card = d
  induction d generalizing T with
  | zero =>
    rw [pow_zero,one_mul]
    exact through_size hu (by omega) hr
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    apply meeting_step hu hi (ha T (by omega))
    intro i hit
    exact ih (by rw [card_insert_of_notMem hit]; omega)
      (by rw [card_insert_of_notMem hit]; omega)

lemma avoid_two (ha : ∀ i j, ¬ Cover H i j)
    (hT : T.card = 2) : ∃ Z ∈ H, Disjoint T Z := by
  obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp hT
  have h := ha i j
  unfold Cover at h
  push Not at h
  obtain ⟨Z,hz,a,b⟩ := h
  exact ⟨Z,hz,by simp [disjoint_insert_left,a,b]⟩

lemma no_pair_size (hk : 5 ≤ k) (hu : H ⊆ X.powersetCard (k-1)) (hi : Meeting H)
    (ha : ∀ i j, ¬ Cover H i j) :
    H.card ≤ 3*(k-1)^2*(X.card-2).choose (k-4) ∨
    H.card ≤ (k-1)^4*(X.card-3).choose (k-5) := by
  by_cases e : ∀ T : Finset V, T.card < 4 → ∃ Z ∈ H, Disjoint T Z
  · right
    have h := branching hu hi (by omega : 4 ≤ k-1) e (T := ∅) (by simp)
    simp only [through,empty_subset,filter_true,card_empty,Nat.sub_zero,
      show k-1-4=k-5 by omega] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  push Not at e
  obtain ⟨U,hc,hU⟩ := e
  left
  rw [sq,mul_assoc,mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ (show U.card ≤ 3 by omega))
  apply meet_bound (fun A hA => not_disjoint_iff_nonempty_inter.mp (hU A hA))
  intro i _
  have h := ha i i
  unfold Cover at h
  push Not at h
  obtain ⟨A,hA,ia,_⟩ := h
  have eq : H.filter (i ∈ ·) = through H {i} := by ext; simp
  rw [deg,eq]
  apply meeting_step hu hi ⟨A,hA,by simp [ia]⟩
  intro j hj
  have ce : (insert j {i} : Finset V).card = 2 := by rw [card_insert_of_notMem hj]; simp
  apply meeting_step hu hi (avoid_two ha ce)
  intro l hl
  have c : (insert l (insert j {i}) : Finset V).card = 3 := by rw [card_insert_of_notMem hl,ce]
  apply (through_size hu c (by omega)).trans
  rw [show k-1-3=k-4 by omega]
  exact Nat.choose_le_choose _ (by omega)

end Furedi.Small
