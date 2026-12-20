module

public import Erdos643Exact.TraceGood

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Split each intersecting link according to whether it has a common point. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

def linkCost (k N u : ℕ) := max
  (u.choose (k-2)+N.choose (k-2-1))
  ((k-1)^2*(u.choose (k-3)+N.choose (k-3-1)))

lemma UniqueExt.good_size (hk : 4 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (h : UniqueExt H W)
    (hh : H ⊆ outside F x) (hs : H ⊆ Y.powersetCard k) (a : V) :
    (goodPart F H x a).card ≤ linkCost k Y.card (Y \ W).card := by
  let G := goodPart F H x a
  have g (A : Finset V) (ha : A ∈ G) : A ∈ good F x a ∧ A ∈ H ∧ a ∈ A := by
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    obtain ⟨ha,aa⟩ := mem_filter.mp ha
    exact ⟨mem_good.mpr ⟨hh ha,aa,e⟩,ha,aa⟩
  have p (A : Finset V) (ha : A ∈ G) : (A.erase a).card = k-1 := by
    rw [card_erase_of_mem (g _ ha).2.2,(mem_powersetCard.mp (hs (g _ ha).2.1)).2]
  rcases G.eq_empty_or_nonempty with e|⟨A,ha⟩
  · change G.card ≤ _
    simp [e]
  by_cases e : ∃ z ∈ A.erase a, ∀ B ∈ G, z ∈ B
  · obtain ⟨z,hz,he⟩ := e
    apply le_max_of_le_left
    apply le_trans _ (h.degree (I := {z,a}) (i := 2) hs (by simp [(mem_erase.mp hz).1]) (by omega))
    apply card_le_card
    intro B hb
    exact mem_through.mpr ⟨(g B hb).2.1,by simp [insert_subset_iff,he B hb,(g B hb).2.2]⟩
  push Not at e
  have m (A : Finset V) (ha : A ∈ G) (B : Finset V) (hb : B ∈ G) :
      (A.erase a ∩ B).Nonempty :=
    (good_meet (by omega) hn hx hu hf (g _ ha).1 (g _ hb).1).mono
      (inter_subset_inter (Subset.refl _) (erase_subset ..))
  apply le_max_of_le_right
  rw [sq,mul_assoc,← p A ha]
  apply meet_bound (m A ha)
  intro z hz
  obtain ⟨B,hb,zb⟩ := e z hz
  rw [p A ha,← p B hb]
  apply meet_bound (Z := B.erase a) (fun C hc => m B hb C (mem_filter.mp hc).1)
  intro y hy
  have yz : y ≠ z := by rintro rfl; exact zb (mem_of_mem_erase hy)
  apply le_trans _ (h.degree (I := {y,z,a}) (i := 3) hs
    (by simp [yz,(mem_erase.mp hy).1,(mem_erase.mp hz).1]) (by omega))
  apply card_le_card
  intro C hc
  obtain ⟨hc,yc⟩ := mem_filter.mp hc
  obtain ⟨hc,zc⟩ := mem_filter.mp hc
  exact mem_through.mpr ⟨(g C hc).2.1,by simp [insert_subset_iff,yc,zc,(g C hc).2.2]⟩

end Furedi.Small
