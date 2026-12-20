module

public import Erdos643Exact.FourOverlap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The degree product counts hits on missing triples. -/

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

lemma hits (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F) :
    3*loadCount X F x+(∑ y ∈ X.erase x, deg (missing X 4 F x) y * deg (outside F x) y) ≤
      (missing X 4 F x).card*(3*(outside F x).card) := by
  let G := outside F x
  let M := missing X 4 F x
  let Y := X.erase x
  have e : (∑ y ∈ Y, deg M y * deg G y) = ∑ A ∈ M, ∑ y ∈ A.erase x, deg G y := by
    have s (A : Finset V) (ha : A ∈ M) :
        ∑ y ∈ A.erase x, deg G y = ∑ y ∈ Y, if y ∈ A then deg G y else 0 := by
      rw [← sum_filter,filter_mem_eq_inter]
      have h : Y ∩ A = A.erase x := by
        ext i
        have g := (mem_star.mp (mem_missing.mp ha).1).1
        simp only [Y,mem_erase,mem_inter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,g h.2⟩,h.2⟩⟩
      rw [h]
    rw [sum_congr rfl s,sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (load_le hx hu hf)) _)
  rw [e,mul_sum,← sum_add_distrib]
  apply sum_le_card_nsmul
  intro A ha
  have p : (A.erase x).card = 3 := by
    obtain ⟨_,ca,xa⟩ := mem_star.mp (mem_missing.mp ha).1
    rw [card_erase_of_mem xa,ca]
  let D := G.filter (Disjoint A)
  have a : (∑ y ∈ A.erase x, deg G y) ≤ 3 * (G.filter fun B => ¬ Disjoint A B).card := by
    rw [← p]
    apply sum_le_card_nsmul
    intro y hy
    apply card_le_card
    intro B hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1,fun h =>
      disjoint_left.mp h (mem_of_mem_erase hy) (mem_filter.mp hb).2⟩
  have he := card_filter_add_card_filter_not (s := G) (Disjoint A)
  unfold G at *
  linarith only [a,he]

end Four
end Furedi.Small
