module

public import Erdos643Exact.LinearSeven

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Simultaneously charge the cuts at intersection two and three. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma common_seven (ha : A ∈ missing X k F x) (hb : B ∈ missing X k F x)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ne : A ≠ B)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (hr : r ≤ 3 ∨ h+r ≤ k) (hi : (A ∩ B).card ≤ r) :
    (completions (outside F x) A B).card ≤ max 7 ((X.card-1-2*(k-3)-1)/2) := by
  have m := completions_meet ha hb hu hf ne
  have cd : (A \ B).card = k-(A ∩ B).card := by
    rw [card_sdiff,inter_comm B A,(mem_star.mp (mem_missing.mp ha).1).2.1]
  have hh' (T) (ht : T ∈ completions (outside F x) A B)
      (U) (hu' : U ∈ completions (outside F x) A B) (e : T ≠ U) :=
    tails_inter hs (mem_inter.mp ht).1 (mem_inter.mp hu').1 e
  by_cases a : h+(A ∩ B).card ≤ k
  · have he : (completions (outside F x) A B).card ≤ 1 := by
      apply card_le_one.mpr
      intro T ht U hu'
      by_contra e
      have l := hh' T ht U hu' e
      have g := card_pos.mpr (m T ht U hu')
      omega
    apply he.trans
    omega
  have e₃ : (A ∩ B).card = 3 := by omega
  have i₃ : SmallInter (completions (outside F x) A B) 1 := by
    intro T U ht hu' e
    have := hh' T ht U hu' e
    omega
  have g := linear_sharp (by decide : 2 ≤ 3) (completions_info ha hu e₃) i₃ m
  have s : (A \ B) ∪ (B \ A) ⊆ X.erase x := by
    obtain ⟨sa,_,xa⟩ := mem_star.mp (mem_missing.mp ha).1
    obtain ⟨sb,_,xb⟩ := mem_star.mp (mem_missing.mp hb).1
    exact subset_erase.mpr ⟨union_subset (sdiff_subset.trans sa) (sdiff_subset.trans sb),
      by simp [xa,xb]⟩
  have d : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ g g' => (mem_sdiff.mp g).2 (mem_sdiff.mp g').1
  have c : (B \ A).card = k-3 := by
    rw [card_sdiff,e₃,(mem_star.mp (mem_missing.mp hb).1).2.1]
  have hx := (mem_star.mp (mem_missing.mp ha).1).1 (mem_star.mp (mem_missing.mp ha).1).2.2
  rw [card_sdiff_of_subset s,card_erase_of_mem hx,card_union_of_disjoint d,c,cd,e₃] at g
  omega


lemma fiber_seven (ha : A ∈ missing X k F x) (hb : B ∈ missing X k F x)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ne : A ≠ B)
    (hs : SmallInter (outside F x) h) (hh : h+2 ≤ k)
    (hr : r ≤ 3 ∨ h+r ≤ k) (hi : (A ∩ B).card ≤ r) :
    (((X.erase x).powersetCard (2*k-1)).filter (fun W =>
      partnerIn x (outside F x) A W ∧ partnerIn x (outside F x) B W)).card ≤
      max 7 ((X.card-1-2*(k-3)-1)/2) := by
  apply le_trans _ (common_seven ha hb hu hf ne hs hh hr hi)
  apply card_le_card_of_injOn (fun W => insert x W \ (A ∪ B))
  · intro W hw
    obtain ⟨_,⟨aw,a⟩,bw,b⟩ := mem_filter.mp hw
    have g : ∀ D E : Finset V, D ⊆ insert x W → insert x W \ E ∈ outside F x →
        insert x W \ (D ∪ E) ∈ tails (outside F x) (D \ E) := by
      intro D E hd he
      rw [mem_tails]
      refine ⟨disjoint_left.mpr fun _ h h' =>
        (mem_sdiff.mp h).2 (mem_union_left _ (mem_sdiff.mp h').1),?_⟩
      have eq : insert x W \ (D ∪ E) ∪ D \ E = insert x W \ E := by
        ext i
        simp only [mem_sdiff,mem_union]
        have e : i ∈ D → i ∈ insert x W := fun h => hd h
        tauto
      rwa [eq]
    exact mem_inter.mpr ⟨g A B aw b,by rw [union_comm A B]; exact g B A bw a⟩
  intro W hw U hu' e
  obtain ⟨hw,⟨aw,_⟩,bw,_⟩ := mem_filter.mp hw
  obtain ⟨hu',⟨au,_⟩,bu,_⟩ := mem_filter.mp hu'
  have he := sdiff_inj (union_subset aw bw) (union_subset au bu) e
  have xw := (subset_erase.mp (mem_powersetCard.mp hw).1).2
  have xu := (subset_erase.mp (mem_powersetCard.mp hu').1).2
  simpa [xw,xu] using congrArg (fun Z : Finset V => Z.erase x) he


lemma fiber_five (ha : A ∈ missing X 5 F x) (hb : B ∈ missing X 5 F x)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (ne : A ≠ B)
    (hs : SmallInter (outside F x) 3) (hn : 18 ≤ X.card) :
    let N := (((X.erase x).powersetCard (2*5-1)).filter (fun W =>
      partnerIn x (outside F x) A W ∧ partnerIn x (outside F x) B W)).card
    10*((X.card-11)*(if (A ∩ B).card ≤ 2 then N else 0) +
      3*(if (A ∩ B).card ≤ 3 then N else 0)) ≤ 21*(X.card-8) := by
  intro N
  split
  · rename_i h
    have e : N ≤ 1 := short_fiber ha hb hu hf ne hs (by decide) (Or.inl (by decide)) h
    rw [ite_eq_left (show (A ∩ B).card ≤ 3 by omega)]
    interval_cases N <;> simp
    omega
  split
  · rename_i h
    have e := fiber_seven ha hb hu hf ne hs (by decide) (Or.inl (by decide)) h
    rw [mul_zero,zero_add]
    unfold N
    omega
  simp

end Furedi.Small
