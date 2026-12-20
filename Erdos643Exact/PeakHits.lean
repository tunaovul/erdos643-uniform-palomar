module

public import Erdos643Exact.ColumnPeak

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The bounds involving hits on the two points of a column. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

lemma hit_base (hn : 11 ≤ X.card) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hb : B ∈ X.powersetCard 2) :
    F.card ≤ hitCount F B + bound (X.card-2) 4 := by
  have c : (X \ B).card = X.card-2 := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hb).1,(mem_powersetCard.mp hb).2]
  have g := inside_four hu hf hi (show X \ B ⊆ X from sdiff_subset) (by omega)
  rw [c,insideCap,ite_eq_left (by omega)] at g
  have a := hit_inside hu B
  omega

lemma peak_hits (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hb : B ∈ X.powersetCard 2) (ha : a ∈ X) (ne : a ∉ B) :
    let w := (through F (insert a B)).card
    F.card+w ≤ hitCount F B + deg F a + avoidCap X.card w := by
  intro w
  let T := insert a B
  have ht : T ∈ X.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset ha (mem_powersetCard.mp hb).1,
      by rw [card_insert_of_notMem ne,(mem_powersetCard.mp hb).2]⟩
  let G := F.filter fun A => ¬ Disjoint B A
  let K := F.filter (a ∈ ·)
  have e : G ∪ K = F.filter fun A => ¬ Disjoint T A := by
    ext A; simp only [G,K,T,mem_union,mem_filter,disjoint_insert_left]; tauto
  have s : through F T ⊆ G ∩ K := by
    intro A hA
    obtain ⟨hA,sa⟩ := mem_through.mp hA
    have p := (mem_powersetCard.mp hb).2
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hA,fun d =>
      disjoint_left.mp d hi (sa (mem_insert_of_mem hi))⟩,mem_filter.mpr ⟨hA,sa (mem_insert_self ..)⟩⟩
  have c : hitCount F T + w ≤ hitCount F B + deg F a := by
    rw [hitCount,← e]
    exact (Nat.add_le_add_left (card_le_card s) _).trans_eq (card_union_add_card_inter G K)
  have g := avoid_four hu hf hi ht
  have b := hit_inside hu T
  change (inside F (X \ T)).card ≤ avoidCap X.card w at g
  omega

lemma hit_avoid (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hb : B ∈ X.powersetCard 2) (hx : x ∈ X) (ne : x ∉ B) :
    (outside F x).card ≤ hitCount (outside F x) B + avoidCap X.card (through F (insert x B)).card := by
  have ht : insert x B ∈ X.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset hx (mem_powersetCard.mp hb).1,
      by rw [card_insert_of_notMem ne,(mem_powersetCard.mp hb).2]⟩
  have e : inside (outside F x) (X \ B) = inside F (X \ insert x B) := by
    ext A
    simp only [mem_inside,mem_outside,subset_sdiff,disjoint_insert_right]
    tauto
  have g := hit_inside (show outside F x ⊆ X.powersetCard 4 from (filter_subset ..).trans hu) B
  rw [e] at g
  exact g.symm.le.trans (Nat.add_le_add_left (avoid_four hu hf hi ht) _)

end Four
end Furedi.Small
