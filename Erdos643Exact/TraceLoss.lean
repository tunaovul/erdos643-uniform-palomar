module

public import Erdos643Exact.TracePacking

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bounding the edges not accounted for by degrees on a trace. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B T D W : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V} {a : ℝ}

open Local

lemma trace_loss (hk : 2 ≤ k) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (ht : T ∈ X.powersetCard (k-1))
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    let w := (through F T).card
    ∃ m : ℕ, (w-k)*m ≤ X.card.choose k ∧
      (F.card:ℝ) ≤ pointSum (degree F) T + m + 2*((X.card-w).choose (k-1):ℝ) := by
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
  refine ⟨(mixed H W).card,by rw [← cw]; exact trace_packing hk hu hf ht,?_⟩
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
  have p := (pure_bound hk (st hx) hu hf hi su).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ cu))
  have hh := (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_right card_biUnion_le _)) p))
  unfold pointSum degree
  exact_mod_cast hh

lemma decay (hk : 32 ≤ k) : 20*(k:ℝ)*(81/100:ℝ)^(k-1) ≤ 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k+1-1=k-1+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
    have h : (32:ℝ) ≤ k := by exact_mod_cast hk
    have g : 20*((k:ℝ)+1)*(81/100) ≤ 20*k := by linarith
    linarith only [ih,mul_le_mul_of_nonneg_right g (show 0 ≤ (81/100:ℝ)^(k-1) by positivity)]

lemma pure_loss {w n : ℕ} (hk : 32 ≤ k) (hn : 1000*k ≤ n)
    (hw : (n:ℝ)/5 ≤ w) :
    20*(k:ℝ)*((n-w).choose (k-1):ℝ) ≤ S n k := by
  have h : n ≤ 5*w := by exact_mod_cast (show (n:ℝ) ≤ 5*w by linarith)
  have v : (0:ℝ) < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have e : ((n-w:ℕ):ℝ)/((n-1:ℕ):ℝ) ≤ 81/100 := by
    rw [div_le_div_iff₀ v (by norm_num)]
    exact_mod_cast (show (n-w)*100 ≤ 81*(n-1) by omega)
  have g := fraction_choose (p := k-1) (show n-w ≤ n-1 by omega) (by omega)
  calc
    _ ≤ 20*(k:ℝ)*((81/100)^(k-1)*S n k) := by
      apply mul_le_mul_of_nonneg_left (g.trans _) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e _) (Nat.cast_nonneg _)
    _ ≤ S n k := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (S_pos (by omega : k ≤ n)).le (decay hk)

end Furedi.Columns
