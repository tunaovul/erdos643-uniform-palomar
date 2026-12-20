module

public import Erdos643Exact.PeakIncidence

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Integer constraints for one ordered pair away from x. -/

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

variable {lo hi P Q : ℕ}

structure Possible (n lo hi w h P Q : ℕ) : Prop where
  left : w ≤ n-3
  right : h ≤ n-3
  miss : lo + forced (n-1) (h-1) ≤ P+(n-3).choose 3
  cost : lo + forced (n-1) (h-1) ≤ (n-1).choose 3
  delete : bound n 4 ≤ P+Q+bound (n-2) 4
  peak : bound n 4+max w h ≤ P+Q+hi+avoidCap n (max w h)
  ext : bound n 4 ≤ hi+Q+avoidCap n w
  inc : 3*bound n 4+(n-1)/4 ≤ 3*hi+4*Q+incCost n w

lemma realize (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (ind : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hm : MaxDegree F X x) (hl : lo ≤ deg F x) (hr : deg F x ≤ hi)
    (hy : y ∈ X.erase x) (hz : z ∈ (X.erase x).erase y) :
    let K := col X 4 F y z
    ∃ h, (∀ i, i ≠ x → deg K i ≤ h) ∧
      Possible X.card lo hi (deg K x) h (hitCount (core F x) {y,z})
        (hitCount (outside F x) {y,z}) := by
  intro K
  obtain ⟨zy,hz⟩ := mem_erase.mp hz
  obtain ⟨yx,hy'⟩ := mem_erase.mp hy
  obtain ⟨zx,hz'⟩ := mem_erase.mp hz
  let B : Finset V := {y,z}
  have hb : B ∈ (X.erase x).powersetCard 2 := mem_powersetCard.mpr
    ⟨insert_subset (mem_erase.mpr ⟨yx,hy'⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨zx,hz'⟩)),by simp [B,Ne.symm zy]⟩
  have ne := (subset_erase.mp (mem_powersetCard.mp hb).1).2
  have hb' : B ∈ X.powersetCard 2 := mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp hb).1.trans (erase_subset ..),(mem_powersetCard.mp hb).2⟩
  obtain ⟨h,hh,hg,eh⟩ := off_peak (by omega) hu hy' hz' zy.symm x
  have hc' : h = 0 ∨ ∃ i ∈ X.erase x, h = (through F (insert i B)).card ∧ i ∉ B := by
    rcases eh with e|⟨i,hi',e,f⟩
    · exact Or.inl e
    exact Or.inr ⟨i,hi',e.trans (peak_count hu zy.symm f),f⟩
  have m := peak_forced hu hf hx hb hc'
  have a := core_left hu hx ne hb'
  have g := card_filter_le (missing X 4 F x) (Disjoint B)
  have e : deg F x + (outside F x).card = F.card := card_filter_add_card_filter_not _
  have q := card_balance (by decide) hx hu
  have f := hit_split F x B
  have ax : deg K x = (through F (insert x B)).card := peak_count hu zy.symm ne
  have w := hit_avoid hu hf ind hb' hx ne
  have t := hit_incidence hn hx hu hf hc ind hb' ne
  have pk : F.card+max (deg K x) h ≤ hitCount F B+hi+avoidCap X.card (max (deg K x) h) := by
    rcases le_or_gt h (deg K x) with l|l
    · rw [max_eq_left l,ax]
      have u := peak_hits hu hf ind hb' hx ne
      omega
    rw [max_eq_right l.le]
    rcases hc' with l'|⟨i,hi',eq,ib⟩
    · omega
    rw [eq]
    have u := peak_hits hu hf ind hb' (mem_erase.mp hi').2 ib
    have b : deg F i ≤ deg F x := Nat.cast_le (α := ℝ) |>.mp (hm i (mem_erase.mp hi').2)
    omega
  have r := hit_base hn hu hf ind hb'
  refine ⟨h,hg,peak_le (by omega) hu hy' hz' zy.symm x,hh,?_,?_,?_,?_,?_,?_⟩
  · exact (Nat.add_le_add_right hl _).trans m
  · norm_num only [show 4-1=3 by decide] at q
    omega
  · rw [← hit_split,← hc]; exact r
  · rw [← hit_split,← hc]; exact pk
  · rw [ax]; unfold B at *; omega
  rw [ax]; unfold B at *; omega

end Four
end Furedi.Small
