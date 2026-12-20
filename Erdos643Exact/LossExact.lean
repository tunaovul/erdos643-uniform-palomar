module

public import Erdos643Exact.PackingExact

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The extension bound of EXTENSION_K4 §3 before relaxing the binomials. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local

lemma loss_exact (hk : 4 ≤ k) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ht : T ∈ X.powersetCard (k-1))
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    let w := (through F T).card
    let N := X.card - (k-1)
    ∃ m : ℕ, (w+1)*m + (N-w).choose k ≤ (N+1).choose k ∧
      (F.card:ℝ) ≤ pointSum (degree F) T + m + ((N-w).choose (k-1):ℝ) := by
  intro w N
  let W := extSet X F T
  let U := (X \ T) \ W
  let H := inside F (X \ T)
  have cw : W.card = w := ext_card (by omega) hu ht
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have cu : U.card = N-w := by
    unfold U N
    rw [card_sdiff_of_subset (show W ⊆ X \ T from filter_subset ..),cw,card_sdiff_of_subset st,ct]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have su : U ⊆ X.erase x := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp (mem_sdiff.mp hy).1
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,a⟩
  refine ⟨(mixed H W).card,by rw [← cw]; exact packing_exact (by omega) hu hf ht,?_⟩
  let G := fun i => F.filter (i ∈ ·)
  have h : F ⊆ (T.biUnion G ∪ mixed H W) ∪ inside (outside F x) U := by
    intro A ha
    have sa := (mem_powersetCard.mp (hu ha)).1
    by_cases h₁ : (T ∩ A).Nonempty
    · obtain ⟨i,hi⟩ := h₁
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨i,(mem_inter.mp hi).1,mem_filter.mpr ⟨ha,(mem_inter.mp hi).2⟩⟩))
    have hs : A ⊆ X \ T := fun i ia =>
      mem_sdiff.mpr ⟨sa ia,fun it => h₁ ⟨i,mem_inter.mpr ⟨it,ia⟩⟩⟩
    by_cases h₂ : (A ∩ W).Nonempty
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_inside.mpr ⟨ha,hs⟩,h₂⟩))
    exact mem_union_right _ (mem_inside.mpr ⟨mem_outside.mpr
      ⟨ha,fun xa => (mem_sdiff.mp (hs xa)).2 hx⟩,
      fun i ia => mem_sdiff.mpr ⟨hs ia,fun iw => h₂ ⟨i,mem_inter.mpr ⟨ia,iw⟩⟩⟩⟩)
  have p := (pure_one hk (st hx) hu hf hi su).trans
    (Nat.choose_le_choose _ cu.le)
  have hh := (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_right card_biUnion_le _)) p))
  unfold pointSum degree
  exact_mod_cast hh

end Furedi.Small

