module

public import Erdos643Exact.PairValid

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Products at the three vertices of a triangle of covers. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {r : ℝ} {K G : Finset (Finset V)}

lemma pair_cover (hs : Valid X 4 F W a t) (hr : 0 ≤ r) (hp : PairValid X F W r)
    (hc : Cover (common X 4 F y z) j l) (hw : w ∈ X)
    (hj : w ≠ j) (hl : w ≠ l) (hne : j ≠ l) :
    joint X 4 F W w y z ≤ 2*r := by
  let K := col X 4 F w y ∩ col X 4 F w z
  have h (A : Finset V) (ha : A ∈ K) : (A ∩ {j,l}).Nonempty := by
    have e : j ∈ A ∨ l ∈ A := by
      simpa only [mem_insert,hj.symm,hl.symm,false_or] using
        hc _ (common_row (by decide) hw ha).2
    exact e.elim (fun g => ⟨j,mem_inter.mpr ⟨g,by simp⟩⟩)
      (fun g => ⟨l,mem_inter.mpr ⟨g,by simp⟩⟩)
  have e := meet_product hs hr hp (Subset.refl K) h
  rw [joint_eq,div_le_iff₀ (mul_pos (hs.pos ..) (hs.pos ..)),mul_assoc]
  simpa [offDiag_card,hne] using e

lemma pair_triangle (hs : Valid X 4 F W a t) (hr : 0 ≤ r) (hp : PairValid X F W r)
    (ha : Cover (common X 4 F y z) i j) (hb : Cover (common X 4 F y z) i l)
    (hc : Cover (common X 4 F y z) j l) :
    ∑ w ∈ X, joint X 4 F W w y z ≤ max 1 (6*r) := by
  by_cases ij : i = j
  · subst j; exact (singleton_joint (by decide) hs ha).trans (le_max_left ..)
  by_cases il : i = l
  · subst l; exact (singleton_joint (by decide) hs hb).trans (le_max_left ..)
  by_cases jl : j = l
  · subst l; exact (singleton_joint (by decide) hs hc).trans (le_max_left ..)
  let D : Finset V := {i,j,l}
  have hd : D.card ≤ 3 := (card_insert_le ..).trans (by
    have := card_insert_le j ({l}:Finset V)
    rw [card_singleton] at this
    omega)
  have h : ∀ w ∈ X \ D, records (common X 4 F y z) w ⊆ ∅ := by
    intro w hw r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨u,v⟩ := mem_product.mp e
    have d : ∀ t ∈ D, t ∈ r.1 → t ∉ r.2 := by
      intro t ht h₁ h₂
      have h : t ∈ ({w}:Finset V) := g ▸ mem_inter.mpr ⟨h₁,h₂⟩
      exact (mem_sdiff.mp hw).2 ((mem_singleton.mp h) ▸ ht)
    have ai := d i (by simp [D])
    have aj := d j (by simp [D])
    have al := d l (by simp [D])
    have a₁ := ha _ u
    have a₂ := ha _ v
    have b₁ := hb _ u
    have b₂ := hb _ v
    have c₁ := hc _ u
    have c₂ := hc _ v
    exfalso
    rcases a₁ with ai'|aj'
    · have h₂ := a₂.resolve_left (ai ai')
      have h₃ := b₂.resolve_left (ai ai')
      exact al (c₁.resolve_left (fun e => aj e h₂)) h₃
    · have h₂ := a₂.resolve_right (aj aj')
      have h₃ := c₂.resolve_left (aj aj')
      exact al (b₁.resolve_left (fun e => ai e h₂)) h₃
  have h' := joint_sum_bound (by omega : 4 ≤ 4) hs sdiff_subset h
  simp only [card_empty,Nat.cast_zero,zero_div] at h'
  have g := sum_le_card_nsmul (X ∩ D) (fun w => joint X 4 F W w y z) (2*r) (by
    intro w hw
    obtain ⟨wx,hw'⟩ := mem_inter.mp hw
    simp only [D,mem_insert,mem_singleton] at hw'
    rcases hw' with rfl|rfl|rfl
    · exact pair_cover hs hr hp hc wx ij il jl
    · exact pair_cover hs hr hp hb wx (Ne.symm ij) jl il
    exact pair_cover hs hr hp ha wx (Ne.symm il) (Ne.symm jl) ij)
  rw [nsmul_eq_mul] at g
  have c : ((X ∩ D).card:ℝ) ≤ 3 := by
    exact_mod_cast ((card_le_card inter_subset_right).trans hd : (X ∩ D).card ≤ 3)
  rw [← sum_inter_add_sum_sdiff X D]
  apply le_trans _ (le_max_right ..)
  linarith only [h',g,mul_le_mul_of_nonneg_right c (show 0 ≤ 2*r by positivity),
    show 3*(2*r) = 6*r by ring]

end Weighted
end Furedi.Small

