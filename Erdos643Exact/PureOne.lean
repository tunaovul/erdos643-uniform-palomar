module

public import Erdos643Exact.EightSpectral
public import Erdos643Exact.TraceLoss

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! One binomial suffices for the part avoiding the extension set. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local

lemma pure_one (hk : 4 ≤ k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hs : U ⊆ X.erase x) :
    (inside (outside F x) U).card ≤ U.card.choose (k-1) := by
  have hh : inside (outside F x) U ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have hU : inside (outside F x) U ⊆ U.powersetCard k := fun A ha =>
    mem_powersetCard.mpr ⟨(mem_inside.mp ha).2,(mem_powersetCard.mp (hu (hh ha))).2⟩
  rcases lt_or_ge U.card (2*k) with h|h
  · apply (card_le_card hU).trans
    rw [card_powersetCard]
    have e := Nat.choose_succ_right_eq U.card (k-1)
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have hl := (card_le_card hs).trans_lt (card_erase_lt_of_mem hx)
  have he : Upper U k := by
    rcases h.eq_or_lt with e|e
    · exact upper_double (by omega) e.symm
    exact hi U (hs.trans (erase_subset ..)) e hl
  apply (he _ hU (hf.mono hh)).trans
  have g : (U.card-1)/k ≤ (U.card-1).choose (k-2) := by
    apply (Nat.div_le_self ..).trans
    apply le_trans _ (choose_lower (by omega) (by omega))
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul_left (U.card-1) (show 2 ≤ U.card-1-1 by omega)
    omega
  have e := Nat.choose_succ_succ (U.card-1) (k-2)
  simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ U.card by omega),show k-2+1=k-1 by omega] at e
  rw [bound,e,add_comm]
  exact Nat.add_le_add_right g _

lemma trace_loss_one (hk : 4 ≤ k) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ht : T ∈ X.powersetCard (k-1))
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    let w := (through F T).card
    ∃ m : ℕ, (w-k)*m ≤ X.card.choose k ∧
      (F.card:ℝ) ≤ pointSum (degree F) T + m + ((X.card-w).choose (k-1):ℝ) := by
  intro w
  let W := extSet X F T
  let U := (X \ T) \ W
  let H := inside F (X \ T)
  have cw : W.card = w := ext_card (by omega) hu ht
  have sw : W ⊆ X := (filter_subset ..).trans sdiff_subset
  have cu : U.card ≤ X.card-w :=
    (card_le_card (show U ⊆ X \ W from sdiff_subset_sdiff sdiff_subset (Subset.refl _))).trans_eq
      ((card_sdiff_of_subset sw).trans (by rw [cw]))
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have su : U ⊆ X.erase x := by
    intro y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp (mem_sdiff.mp hy).1
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,a⟩
  refine ⟨(mixed H W).card,by rw [← cw]; exact trace_packing (by omega) hu hf ht,?_⟩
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
    (Nat.choose_le_choose _ cu)
  have hh := (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_right card_biUnion_le _)) p))
  unfold pointSum degree
  exact_mod_cast hh

end Furedi.Small
