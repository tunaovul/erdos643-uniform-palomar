module

public import Erdos643Exact.CoverLinks

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Ordered columns and their common rows. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {w y z : V} {s : ℝ}

def col (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (w y : V) :=
  (X.powersetCard (k-2)).filter fun A =>
    w ≠ y ∧ w ∉ A ∧ y ∉ A ∧ insert y (insert w A) ∈ F

lemma col_comm (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (w y : V) :
    col X k F w y = col X k F y w := by
  ext
  simp only [col,mem_filter,insert_comm y w,ne_comm (a := w) (b := y)]
  tauto

lemma col_union (h : A ∈ col X k F w y) :
    Disjoint {w,y} A ∧ A ∪ {w,y} ∈ F := by
  obtain ⟨_,_,a,b,c⟩ := mem_filter.mp h
  simpa [disjoint_insert_left,a,b,union_comm A,insert_comm w y] using c

def common (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (y z : V) :=
  (X.powersetCard (k-1)).filter fun A =>
    y ∉ A ∧ z ∉ A ∧ insert y A ∈ F ∧ insert z A ∈ F

lemma common_inter (hk : 4 ≤ k) (hf : Admissible F) (he : y ≠ z)
    (ha : A ∈ common X k F y z) (hb : B ∈ common X k F y z) : (A ∩ B).Nonempty := by
  obtain ⟨ha,h₁,h₂,h₃,h₄⟩ := mem_filter.mp ha
  obtain ⟨_,h₅,h₆,h₇,h₈⟩ := mem_filter.mp hb
  have ca := (mem_powersetCard.mp ha).2
  apply not_disjoint_iff_nonempty_inter.mp
  exact hf.common_completions (singleton_nonempty y) (card_pos.mp (by omega : 0 < A.card))
    (B := {z}) (by simp [he]) (by simp [h₁,h₂]) (by simp [h₅,h₆])
    (by simpa) (by simpa) (by simpa) (by simpa)

lemma common_row (hk : 4 ≤ k) (hw : w ∈ X)
    (ha : A ∈ col X k F w y ∩ col X k F w z) :
    w ∉ A ∧ insert w A ∈ common X k F y z := by
  obtain ⟨ha,hb⟩ := mem_inter.mp ha
  obtain ⟨hu,e,a,b,c⟩ := mem_filter.mp ha
  obtain ⟨_,e',_,b',c'⟩ := mem_filter.mp hb
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  refine ⟨a,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hw hs,?_⟩,
    by simp [e.symm,b],by simp [e'.symm,b'],c,c'⟩⟩
  rw [card_insert_of_notMem a,hc]; omega

lemma common_small (hk : 4 ≤ k) (hw : w ∈ X) :
    (col X k F w y ∩ col X k F w z).card ≤ deg (common X k F y z) w := by
  apply card_le_card_of_injOn (insert w)
  · exact fun A ha => mem_filter.mpr ⟨(common_row hk hw ha).2,mem_insert_self ..⟩
  · intro A ha B hb e
    simpa [(common_row hk hw ha).1,(common_row hk hw hb).1] using
      congrArg (fun T : Finset V => T.erase w) e

lemma col_links (hk : 4 ≤ k) (hf : Admissible F) (X : Finset V) (he : y ≠ z) :
    ∃ E : Finset V, E.card ≤ 2*k ∧ ∀ w ∈ X, w ∉ E →
      (col X k F w y ∩ col X k F w z).card ≤ k^2 * (X.card-2).choose (k-4) ∨
      pairs (col X k F w y ∩ col X k F w z) = ∅ := by
  obtain ⟨E,ce,h⟩ := few_links hk (show common X k F y z ⊆ X.powersetCard (k-1)
    from filter_subset ..) (fun _ a _ b => common_inter hk hf he a b)
  refine ⟨E,ce,fun w hw we => ?_⟩
  rcases h w we with h|h
  · exact Or.inl ((common_small hk hw).trans h)
  right
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨A,B⟩ ht
  obtain ⟨ht,d⟩ := mem_filter.mp ht
  obtain ⟨a,b⟩ := mem_product.mp ht
  obtain ⟨i,e,ia,ib⟩ := h _ (common_row hk hw a).2 _ (common_row hk hw b).2
  exact disjoint_left.mp d ((mem_insert.mp ia).resolve_left e) ((mem_insert.mp ib).resolve_left e)

end Furedi.Columns
