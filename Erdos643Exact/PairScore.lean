module

public import Erdos643Exact.PairAdjacent

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Joint bound one in rank four. -/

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

lemma no_pair_four (hu : H ⊆ X.powersetCard 3) (hi : Meeting H)
    (lim : ∀ T : Finset V, T.card = 3 → (through H T).card ≤ 1)
    (ha : ∀ i j, ¬ Cover H i j) : H.card ≤ 21 := by
  rcases H.eq_empty_or_nonempty with e|⟨U,hU⟩
  · simp [e]
  have hc := (mem_powersetCard.mp (hu hU)).2
  have pair (D : Finset V) (hd : D.card = 2) : (through H D).card ≤ 3*1 := by
    apply meeting_step hu hi (avoid_two ha hd)
    intro l hl
    exact lim _ (by rw [card_insert_of_notMem hl,hd])
  obtain ⟨i,ii⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨B,hB,d⟩ := avoid_two ha
    (show (U.erase i).card = 2 by rw [card_erase_of_mem ii,hc])
  have ib : i ∈ B := by
    obtain ⟨z,hz⟩ := hi U hU B hB
    obtain ⟨zu,zb⟩ := mem_inter.mp hz
    by_contra h
    exact disjoint_left.mp d (mem_erase.mpr ⟨by rintro rfl; contradiction,zu⟩) zb
  have o : (outside H i).card ≤ 2*(2*(3*1)) := by
    apply trim_meet (k := 4) hu hi hU ii (Subset.refl _)
    intro j hj ne
    apply trim_meet (k := 4) hu hi hB ib (filter_subset ..)
    intro z hz _
    have nj : z ≠ j := by rintro rfl; exact disjoint_left.mp d (mem_erase.mpr ⟨ne,hj⟩) hz
    apply le_trans _ (pair {z,j} (by simp [nj]))
    apply card_le_card
    intro A hA
    obtain ⟨hA,za⟩ := mem_filter.mp hA
    obtain ⟨hA,ja⟩ := mem_filter.mp hA
    exact mem_through.mpr ⟨(mem_outside.mp hA).1,by simp [insert_subset_iff,za,ja]⟩
  have e : (H.filter (i ∈ ·)).card + (outside H i).card = H.card :=
    card_filter_add_card_filter_not _
  rw [← e]
  apply Nat.add_le_add (show _ ≤ 3*(3*1) from ?_) o
  have h := ha i i
  unfold Cover at h
  push Not at h
  obtain ⟨A,hA,ia,_⟩ := h
  have eq : H.filter (i ∈ ·) = through H {i} := by ext; simp
  rw [eq]
  apply meeting_step hu hi ⟨A,hA,by simp [ia]⟩
  intro j hj
  have ce : (insert j {i} : Finset V).card = 2 := by rw [card_insert_of_notMem hj]; simp
  exact pair _ ce


lemma joint_four (hs : Valid X 4 F W a t) (hp : PairValid X F W r) (h : FourJoint a t r)
    (hf : Admissible F) (hne : y ≠ z) :
    ∑ w ∈ X, joint X 4 F W w y z ≤ 1 := by
  let H := common X 4 F y z
  have hu : H ⊆ X.powersetCard 3 := filter_subset ..
  have hi : Meeting H := fun _ a _ b => common_inter (by decide) hf hne a b
  have lim : ∀ T : Finset V, T.card = 3 → (through H T).card ≤ 1 :=
    fun T hT => (Local.through_le H hT).trans (Local.maxThrough_full hu)
  by_cases h₀ : ∀ i j, ¬ Cover H i j
  · have g : ∀ w ∈ X, records H w ⊆ H ×ˢ H := fun _ _ => filter_subset ..
    apply (joint_sum_bound (by decide) hs (Subset.refl _) g).trans
    rw [card_product,Nat.cast_mul,← sq,div_le_iff₀ (pow_pos hs.ha _)]
    rw [one_mul]
    apply pow_le_pow_left₀ (by positivity)
    exact (Nat.cast_le.mpr (no_pair_four hu hi lim h₀)).trans (by simpa using h.large)
  push Not at h₀
  obtain ⟨i,j,hc⟩ := h₀
  by_cases aa : ∀ l, l ≠ i → ¬ Cover H j l
  · by_cases bb : ∀ l, l ≠ j → ¬ Cover H i l
    · have ij : i ≠ j := by
        rintro rfl
        have h : ∀ l, Cover H i l := fun _ A ha => Or.inl ((hc A ha).elim id id)
        by_cases e : y = i
        · exact aa z (by rintro rfl; exact hne e) (h z)
        exact aa y e (h y)
      apply (isolated_score (by decide) hs ij hc (isolated_trim (k := 4) hu hi lim hc aa)
        (isolated_trim (k := 4) hu hi lim (cover_swap hc) bb)).trans
      norm_num
      exact h.isolated
    push Not at bb
    obtain ⟨l,ne,hd⟩ := bb
    exact pair_adjacent hs hp hi hc hd ne.symm h lim
  push Not at aa
  obtain ⟨l,ne,hd⟩ := aa
  exact pair_adjacent hs hp hi (cover_swap hc) hd ne.symm h lim

end Weighted
end Furedi.Small


