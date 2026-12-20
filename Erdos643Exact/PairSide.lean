module

public import Erdos643Exact.PairTriangle

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The contribution of records away from a chosen cover point. -/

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

lemma pair_out {d : ℝ} (hs : Valid X 4 F W a t)
    (hj : Cover (common X 4 F y z) i j) (hl : Cover (common X 4 F y z) i l)
    (hne : j ≠ l) (hd : 0 ≤ d)
    (hg : i ∈ X → joint X 4 F W i y z ≤ d) :
    (∑ w ∈ X, joint X 4 F W w y z) ≤
      d+6*((outside (common X 4 F y z) i).card:ℝ)/(t*a) := by
  let G := outside (common X 4 F y z) i
  have hu : G ⊆ X.powersetCard 3 := (filter_subset ..).trans (filter_subset ..)
  have g : ∑ w ∈ X \ {i}, deg G w ≤ G.card*3 :=
    (sum_le_sum_of_subset sdiff_subset).trans (sum_degrees hu).le
  rw [← sum_inter_add_sum_sdiff X {i}]
  apply add_le_add
  · by_cases e : i ∈ X
    · simpa [inter_eq_right.mpr (singleton_subset_iff.mpr e)] using hg e
    simpa [e] using hd
  apply le_trans (sum_le_sum fun w hw =>
    side_cost (F := F) (k := 4) (y := y) (z := z) (i := i) (by decide)
      hs (mem_sdiff.mp hw).1 (by simpa using (mem_sdiff.mp hw).2) hj hl hne)
  rw [← sum_div,← mul_sum,← Nat.cast_sum]
  have h := Nat.cast_le (α := ℝ) |>.mpr g
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  apply div_le_div_of_nonneg_right _ (mul_pos hs.ht hs.ha).le
  unfold G at h
  linarith only [h]

lemma hit_common (hi : Meeting (common X 4 F y z)) (hw : w ∈ X)
    (ht : T ∈ outside (common X 4 F y z) w)
    (h : U ∈ col X 4 F w y ∩ col X 4 F w z) :
    (U ∩ T).Nonempty := by
  obtain ⟨ht,wt⟩ := mem_outside.mp ht
  obtain ⟨i,hi⟩ := hi _ (common_row (by decide) hw h).2 _ ht
  obtain ⟨iu,it⟩ := mem_inter.mp hi
  exact ⟨i,mem_inter.mpr ⟨(mem_insert.mp iu).resolve_left (by rintro rfl; contradiction),it⟩⟩

lemma pair_one (hs : Valid X 4 F W a t) (hr : 0 ≤ r) (hp : PairValid X F W r)
    (hi : Meeting (common X 4 F y z)) (hw : w ∈ X)
    (ht : T ∈ outside (common X 4 F y z) w) : joint X 4 F W w y z ≤ 6*r := by
  have e := meet_product hs hr hp (Subset.refl _) (fun _ h => hit_common hi hw ht h)
  have c := (mem_powersetCard.mp (mem_filter.mp (mem_outside.mp ht).1).1).2
  rw [joint_eq,div_le_iff₀ (mul_pos (hs.pos ..) (hs.pos ..)),mul_assoc]
  norm_num [offDiag_card,c] at e
  exact e

end Weighted
end Furedi.Small
