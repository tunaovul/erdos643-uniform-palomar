module

public import Erdos643Exact.BucketCover

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Step 6. The second coordinate distinguishes ordered buckets sharing a tail.
For disjoint common tails all fully regular pairs agree up to orientation. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X T U : Finset V} {F : Finset (Finset V)}
    {x a b c d : V} {k : ℕ}

lemma same_end (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ha : a ∈ regular X k F x) (hc : c ∈ regular X k F x) (hab : a ≠ b) (hcb : c ≠ b)
    (ht : T ∈ tails (outside F x) {a,b}) (ht' : T ∈ tails (outside F x) {c,b}) :
    a = c := by
  have h : ∀ y : V, y ≠ b → T ∈ tails (outside F x) {y,b} →
      y ∉ insert b T ∧ insert y (insert b T) ∈ outside F x := by
    intro y ny hy
    obtain ⟨hd,hy⟩ := mem_tails.mp hy
    have n : y ∉ T := fun e => disjoint_left.mp hd e (mem_insert_self ..)
    exact ⟨by simp [ny,n],by simpa [union_comm] using hy⟩
  exact extension_unique hk hn hx hu hf ha hc (h a hab ht).1 (h c hcb ht').1
    (h a hab ht).2 (h c hcb ht').2

lemma meet_pairs (hf : Admissible F) (ht : T.Nonempty) (hd : Disjoint T U)
    (h₁ : T ∈ tails (outside F x) {a,b}) (h₂ : U ∈ tails (outside F x) {a,b})
    (h₃ : T ∈ tails (outside F x) {c,d}) (h₄ : U ∈ tails (outside F x) {c,d}) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  obtain ⟨d₁,h₁⟩ := mem_tails.mp h₁
  obtain ⟨d₂,h₂⟩ := mem_tails.mp h₂
  obtain ⟨d₃,h₃⟩ := mem_tails.mp h₃
  obtain ⟨d₄,h₄⟩ := mem_tails.mp h₄
  have h := hf.common_completions ht (insert_nonempty ..) hd
    (disjoint_union_right.mpr ⟨d₁.symm,d₂.symm⟩) (disjoint_union_right.mpr ⟨d₃.symm,d₄.symm⟩)
    (mem_outside.mp h₁).1 (mem_outside.mp h₂).1 (mem_outside.mp h₃).1 (mem_outside.mp h₄).1
  obtain ⟨g,ha,hb⟩ := not_disjoint_iff.mp h
  simp only [mem_insert,mem_singleton] at ha hb
  grind

lemma same_regular_pair (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ht : T.Nonempty) (hd : Disjoint T U)
    (ha : Valid X k F x (a,b)) (hc : Valid X k F x (c,d))
    (hb : b ∈ regular X k F x) (hd' : d ∈ regular X k F x)
    (h₁ : T ∈ tails (outside F x) {a,b}) (h₂ : U ∈ tails (outside F x) {a,b})
    (h₃ : T ∈ tails (outside F x) {c,d}) (h₄ : U ∈ tails (outside F x) {c,d}) :
    d ∈ ({a,b} : Finset V) := by
  obtain ⟨ha,_,ab⟩ := ha
  obtain ⟨hc,_,cd⟩ := hc
  change a ≠ b at ab
  change c ≠ d at cd
  rcases meet_pairs hf ht hd h₁ h₂ h₃ h₄ with e|e|e|e
  · subst c
    rw [pair_comm a b] at h₁
    rw [pair_comm a d] at h₃
    exact mem_insert.mpr (.inr (mem_singleton.mpr
      (same_end hk hn hx hu hf hd' hb cd.symm ab.symm h₃ h₁)))
  · simp [e]
  · subst c
    rw [pair_comm b d] at h₃
    exact mem_insert.mpr (.inl (same_end hk hn hx hu hf hd' ha cd.symm ab h₃ h₁))
  · simp [e]

end Furedi.Local
