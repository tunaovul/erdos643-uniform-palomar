module

public import Erdos643Exact.FiveFinish

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A trace has at most one extension from W in the family on the complement. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

def UniqueExt (H : Finset (Finset V)) (W : Finset V) : Prop :=
  ∀ ⦃A⦄, A ∈ H → ∀ ⦃B⦄, B ∈ H → ∀ ⦃a⦄, a ∈ A ∩ W →
    ∀ ⦃b⦄, b ∈ B ∩ W → A.erase a = B.erase b → a = b

lemma trace_unique (hf : Admissible F) (ht : T.Nonempty) :
    UniqueExt (inside F (X \ T)) (extSet X F T) := by
  intro A ha B hb y hy z hz eq
  obtain ⟨ha,sa⟩ := mem_inside.mp ha
  obtain ⟨hb,sb⟩ := mem_inside.mp hb
  obtain ⟨ya,yw⟩ := mem_inter.mp hy
  obtain ⟨zb,zw⟩ := mem_inter.mp hz
  have yt := (mem_sdiff.mp (sa ya)).2
  have zt := (mem_sdiff.mp (sb zb)).2
  have d : Disjoint T (A.erase y) := disjoint_left.mpr fun i it ia =>
    (mem_sdiff.mp (sa (mem_of_mem_erase ia))).2 it
  by_contra ne
  exact hf.common_completions ht (singleton_nonempty y) d (W := {z})
    (by simp [yt]) (by rw [eq]; simp [zt])
    (by simpa using (mem_filter.mp yw).2) (by simpa [insert_erase ya])
    (by simpa using (mem_filter.mp zw).2) (by rw [eq]; simpa [insert_erase zb]) (by simp [ne])

lemma UniqueExt.drops_one (h : UniqueExt H W) (hg : F ⊆ H) (Z : Finset V) :
    (F.bipartiteBelow (drops W) Z).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha,a,aa,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,b,bb,eb⟩ := mem_filter.mp hb
  have e := ea.trans eb.symm
  obtain rfl := h (hg ha) (hg hb) aa bb e
  simpa [insert_erase (mem_inter.mp aa).1,insert_erase (mem_inter.mp bb).1] using
    congrArg (insert a) e

end Furedi.Small
