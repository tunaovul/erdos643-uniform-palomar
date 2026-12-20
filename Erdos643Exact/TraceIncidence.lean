module

public import Erdos643Exact.OutsideTrace

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Incidence inequality for a trace through x. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

lemma trace_incidence (hk : 4 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (ht : T ∈ traces X k {x}) :
    let N := X.card-(k-1)
    let w := (through F T).card
    let u := N-w
    ∃ d : ℕ, w ≤ N ∧ (w+1)*d ≤ u*N.choose (k-1) ∧
      (k-1)*(outside F x).card ≤ k*(∑ y ∈ T \ {x}, deg (outside F x) y)
        + d + u.choose (k-1)*k + w*linkCost k N u := by
  intro N w u
  let Y := X \ T
  let W := extSet X F T
  let H := inside F Y
  obtain ⟨ht,xt⟩ := mem_through.mp ht
  have tx := singleton_subset_iff.mp xt
  obtain ⟨st,ct⟩ := mem_powersetCard.mp ht
  have hw : W ⊆ Y := filter_subset ..
  have sy : Y ⊆ X.erase x := fun _ h => mem_erase.mpr
    ⟨by rintro rfl; exact (mem_sdiff.mp h).2 tx,(mem_sdiff.mp h).1⟩
  have hh : H ⊆ outside F x := fun A ha => mem_outside.mpr
    ⟨(mem_inside.mp ha).1,fun xa => (mem_sdiff.mp ((mem_inside.mp ha).2 xa)).2 tx⟩
  have hs : H ⊆ Y.powersetCard k := fun _ ha => mem_powersetCard.mpr
    ⟨(mem_inside.mp ha).2,(mem_powersetCard.mp (hu (mem_inside.mp ha).1)).2⟩
  have h : UniqueExt H W := trace_unique hf ⟨x,tx⟩
  have h₁ := nonext_count hs hh W (pure_one hk hx hu hf hi (sdiff_subset.trans sy))
  have h₂ := (h.good_bound (by omega) hx hu hh).trans
    (Nat.add_le_add_right (sum_le_card_nsmul W _ _ (fun a _ =>
      h.good_size hk hn hx hu hf hh hs a)) _)
  have h₃ := sum_sdiff (f := deg H) hw
  rw [sum_degrees hs] at h₃
  have cy : Y.card = N := by unfold Y N; rw [card_sdiff_of_subset st,ct]
  have cw : W.card = w := ext_card (by omega) hu ht
  have cu : (Y \ W).card = u := by rw [card_sdiff_of_subset hw,cy,cw]
  rw [← cu,← cw,← cy]
  refine ⟨_,card_le_card hw,h.mixed_total (by omega) hs hw,?_⟩
  have h₄ := Nat.mul_le_mul_left k (charge_trace hu x T)
  have h₅ : (missing X k F x).card ≤ (outside F x).card := by
    rw [outside_eq (by omega) hx hu hc]
    exact Nat.le_add_right ..
  rw [smul_eq_mul] at h₂
  change k * (outside F x).card ≤ k * (H.card + _) at h₄
  rw [Nat.sub_mul,Nat.one_mul]
  apply Nat.sub_le_of_le_add
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Furedi.Small
