module

public import Erdos643Exact.DoubleBad

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! At most v good incidences per point for outside triple degree two. -/

@[expose] public section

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

lemma small_pair (h : TwoExt H) (hu : H ⊆ Y.powersetCard 4)
    (hi : I.card = 2) : (through H I).card ≤ Y.card := by
  let K := tails H I
  have s : K ⊆ Y.powersetCard 2 := fun T ht => mem_powersetCard.mpr
    ⟨subset_union_left.trans (mem_powersetCard.mp (hu (mem_tails.mp ht).2)).1,
      by rw [tail_size hu ht,hi]⟩
  have e (a : V) : deg K a ≤ 2 := by
    have g := Local.tail_degree (show K ⊆ tails H I from Subset.refl _) {a}
    rw [hi,card_singleton] at g
    simpa [deg,through] using g.trans (maxThrough_le h)
  have g := sum_le_card_nsmul Y (deg K) 2 fun a _ => e a
  rw [sum_degrees s,show K = tails H I from rfl,card_tails,smul_eq_mul] at g
  omega

lemma double_good (hn : 20 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (h : TwoExt (outside F x)) (a : V) :
    (good F x a).card ≤ X.card-1 := by
  let H := outside F x
  have hs := outside_sub (x := x) hu
  let G := good F x a
  have g (A : Finset V) (ha : A ∈ G) : A ∈ good F x a ∧ A ∈ H ∧ a ∈ A :=
    ⟨ha,(mem_good.mp ha).1,(mem_good.mp ha).2.1⟩
  have p (A : Finset V) (ha : A ∈ G) : (A.erase a).card = 3 := by
    rw [card_erase_of_mem (g _ ha).2.2,(mem_powersetCard.mp (hs (g _ ha).2.1)).2]
  rcases G.eq_empty_or_nonempty with e|⟨A,ha⟩
  · change G.card ≤ _
    simp [e]
  by_cases e : ∃ z ∈ A.erase a, ∀ B ∈ G, z ∈ B
  · obtain ⟨z,hz,he⟩ := e
    apply le_trans _ ((small_pair (I := {z,a}) h hs
      (by simp [(mem_erase.mp hz).1])).trans_eq (card_erase_of_mem hx))
    apply card_le_card
    intro B hb
    exact mem_through.mpr ⟨(g B hb).2.1,by simp [insert_subset_iff,he B hb,(g B hb).2.2]⟩
  push Not at e
  have m (A : Finset V) (ha : A ∈ G) (B : Finset V) (hb : B ∈ G) :
      (A.erase a ∩ B).Nonempty :=
    (good_meet (by decide) (by omega) hx hu hf (g _ ha).1 (g _ hb).1).mono
      (inter_subset_inter (Subset.refl _) (erase_subset ..))
  apply le_trans (b := 3*(3*2)) _ (by omega)
  rw [← p A ha]
  apply meet_bound (m A ha)
  intro z hz
  obtain ⟨B,hb,zb⟩ := e z hz
  rw [p A ha,← p B hb]
  apply meet_bound (Z := B.erase a) (fun C hc => m B hb C (mem_filter.mp hc).1)
  intro y hy
  have yz : y ≠ z := by rintro rfl; exact zb (mem_of_mem_erase hy)
  apply le_trans _ (h {y,z,a}
    (by simp [yz,(mem_erase.mp hy).1,(mem_erase.mp hz).1]))
  apply card_le_card
  intro C hc
  obtain ⟨hc,yc⟩ := mem_filter.mp hc
  obtain ⟨hc,zc⟩ := mem_filter.mp hc
  exact mem_through.mpr ⟨(g C hc).2.1,by simp [insert_subset_iff,yc,zc,(g C hc).2.2]⟩


lemma double_missing (hn : 20 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (h : TwoExt (outside F x)) :
    2*(missing X 4 F x).card + 4*((X.card-1)/4) ≤ (X.card-1)*(X.card-1) := by
  have g := double_bad hx hu h
  rw [outside_eq (by decide) hx hu hc] at g
  have b := sum_le_card_nsmul (X.erase x) (fun a => (good F x a).card) (X.card-1)
    (fun a _ => double_good hn hx hu hf h a)
  rw [card_erase_of_mem hx,smul_eq_mul] at b
  omega

end Four
end Furedi.Small
