module

public import Erdos643Exact.GrandTotal

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Realize an admissible symmetric weight in each column. -/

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

variable {p : Rates} {lo hi P Q : ℕ}

def Rates.allPairs (p : Rates) (n lo hi : ℕ) : Prop :=
  ∀ w h P Q : ℕ, Possible n lo hi w h P Q →
    ∃ L ≤ p.price n hi w P Q, p.fits w h L

lemma fee_bound (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (ind : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hm : MaxDegree F X x) (hl : lo ≤ deg F x) (hr : deg F x ≤ hi)
    (hv : p.valid) (hp : p.fits 0 ((X.card-3:ℕ):ℝ) p.centre)
    (he : p.allPairs X.card lo hi)
    (hy : y ∈ X) (hz : z ∈ X.erase y) :
    Affordable (col X 4 F y z) p.base p.linear p.prod p.scale p.half (p.fee X hi F x y z) := by
  obtain ⟨zy,hz'⟩ := mem_erase.mp hz
  have hs : col X 4 F y z ⊆ X.powersetCard 2 := filter_subset ..
  unfold Rates.fee
  split
  · rename_i h
    have g : degree (col X 4 F y z) x = 0 := by
      have a : deg (col X 4 F y z) x = 0 := by
        by_contra! e
        exact (peak_pos (Nat.pos_of_ne_zero e)).2 (by rcases h with rfl|rfl <;> simp)
      exact (Nat.cast_eq_zero (R := ℝ)).mpr a
    apply Rates.works (x := x) hv hs (d := ((X.card-3:ℕ):ℝ)) _
      (Nat.cast_nonneg _) (by rwa [g])
    exact fun i _ => Nat.cast_le.mpr (peak_le (by omega) hu hy hz' zy.symm i)
  rename_i h
  obtain ⟨yx,zx⟩ := not_or.mp h
  obtain ⟨m,g,k⟩ := realize hn hx hu hf hc ind hm hl hr (mem_erase.mpr ⟨yx,hy⟩)
    (mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz'⟩⟩)
  obtain ⟨L,hl,hL⟩ := he _ _ _ _ k
  exact Affordable.mono (Rates.works (x := x) hv hs (fun i h => Nat.cast_le.mpr (g i h))
    (Nat.cast_nonneg _) hL) hl

end Four
end Furedi.Small
