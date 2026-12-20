module

public import Erdos643Exact.Completions

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting common buckets of two disjoint heavy tails. -/

@[expose] public section

open Finset
namespace Furedi.Local
variable {V : Type*} [DecidableEq V] {X T U : Finset V} {F : Finset (Finset V)}
    {x : V} {k : ℕ} {P : Finset (V × V)}

lemma joint_count (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hp : ∀ z ∈ P, Valid X k F x z)
    (ht : T ∈ heavy X k F x 2) (hd : Disjoint T U) :
    (P.filter fun z => T ∈ red X k F x z ∧ U ∈ red X k F x z).card ≤
      (exceptional X k F x).card + 2 := by
  let C := P.filter fun z => T ∈ red X k F x z ∧ U ∈ red X k F x z
  let W := regular X k F x
  let E := exceptional X k F x
  have h : ∀ z ∈ C, Valid X k F x z ∧ T ∈ tails (outside F x) {z.1,z.2} ∧
      U ∈ tails (outside F x) {z.1,z.2} := by
    intro z hz
    obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
    exact ⟨hp z hz,(mem_inter.mp h₁).1,(mem_inter.mp h₂).1⟩
  have hne : T.Nonempty :=
    card_pos.mp (by rw [(mem_powersetCard.mp (mem_filter.mp ht).1).2]; omega)
  have he : (C.image Prod.snd).card = C.card := by
    apply card_image_of_injOn
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
    change b = d at e
    subst d
    obtain ⟨⟨wa,_,ab⟩,h₁,_⟩ := h _ ha
    obtain ⟨⟨wc,_,cb⟩,h₂,_⟩ := h _ hc
    exact Prod.ext (same_end (by omega) hn hx hu hf wa wc ab cb h₁ h₂) rfl
  change C.card ≤ E.card + 2
  rw [← he]
  rcases (C.filter fun z => z.2 ∈ W).eq_empty_or_nonempty with h₀|⟨⟨a,b⟩,hz⟩
  · have hs : C.image Prod.snd ⊆ E := by
      intro d hd'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd'
      by_contra e
      exact (eq_empty_iff_forall_notMem.mp h₀ z) (mem_filter.mpr
        ⟨hz,mem_sdiff.mpr ⟨(h _ hz).1.2.1,e⟩⟩)
    exact (card_le_card hs).trans (Nat.le_add_right ..)
  · obtain ⟨hz,wb⟩ := mem_filter.mp hz
    obtain ⟨ha,h₁,h₂⟩ := h _ hz
    have hs : C.image Prod.snd ⊆ insert a (insert b E) := by
      intro y hy
      obtain ⟨⟨c,d⟩,hc,rfl⟩ := mem_image.mp hy
      obtain ⟨hc,h₃,h₄⟩ := h _ hc
      by_cases e : d ∈ E
      · exact mem_insert_of_mem (mem_insert_of_mem e)
      have wd : d ∈ W := mem_sdiff.mpr ⟨hc.2.1,e⟩
      have e' := same_regular_pair (by omega) hn hx hu hf hne hd ha hc wb wd h₁ h₂ h₃ h₄
      exact (insert_subset (mem_insert_self ..)
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self ..)))) e'
    exact (card_le_card hs).trans ((card_insert_le ..).trans
      (Nat.succ_le_succ (card_insert_le ..)))

end Furedi.Local
