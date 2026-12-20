module

public import Erdos643Exact.PeakForced

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Complementary bound for the outside hit count using unique extensions. -/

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

def incCost (n w : ℕ) :=
  let N := n-3
  let u := N-w
  u*N.choose 3/(w+1) + u.choose 3*4 + w*linkCost 4 N u

lemma hit_incidence (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hb : B ∈ X.powersetCard 2) (ne : x ∉ B) :
    3*(outside F x).card + (X.card-1)/4 ≤
      4*hitCount (outside F x) B + incCost X.card (through F (insert x B)).card := by
  have hk : 4 ≤ 4 := le_rfl
  let T := insert x B
  have ht : T ∈ traces X 4 {x} := mem_through.mpr
    ⟨mem_powersetCard.mpr ⟨insert_subset hx (mem_powersetCard.mp hb).1,
      by rw [show T = insert x B from rfl,card_insert_of_notMem ne,(mem_powersetCard.mp hb).2]⟩,
      singleton_subset_iff.mpr (mem_insert_self ..)⟩
  let N := X.card-3
  let w := (through F T).card
  let u := N-w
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
  have hs : H ⊆ Y.powersetCard 4 := fun _ ha => mem_powersetCard.mpr
    ⟨(mem_inside.mp ha).2,(mem_powersetCard.mp (hu (mem_inside.mp ha).1)).2⟩
  have h : UniqueExt H W := trace_unique hf ⟨x,tx⟩
  have h₁ := nonext_count hs hh W (pure_one hk hx hu hf hi (sdiff_subset.trans sy))
  have h₂ := (h.good_bound (by omega) hx hu hh).trans
    (Nat.add_le_add_right (sum_le_card_nsmul W _ _ (fun a _ =>
      h.good_size hk (by omega) hx hu hf hh hs a)) _)
  have h₃ := sum_sdiff (f := deg H) hw
  rw [sum_degrees hs] at h₃
  have cy : Y.card = N := by unfold Y N; rw [card_sdiff_of_subset st,ct]
  have cw : W.card = w := ext_card (by omega) hu ht
  have cu : (Y \ W).card = u := by rw [card_sdiff_of_subset hw,cy,cw]

  have h₄ := h.mixed_total (by decide) hs hw
  rw [cy,cw,cu] at h₄
  have b := (Nat.le_div_iff_mul_le (by omega : 0 < w+1)).mpr ((mul_comm ..).le.trans h₄)
  have e : inside (outside F x) (X \ B) = H := by
    ext A
    simp only [H,Y,T,mem_inside,mem_outside,subset_sdiff,disjoint_insert_right]
    tauto
  have g := hit_inside (show outside F x ⊆ X.powersetCard 4 from (filter_subset ..).trans hu) B
  rw [e] at g
  rw [cu] at h₁
  rw [smul_eq_mul,cw,cy,cu] at h₂
  have h₅ := outside_eq (by decide) hx hu hc
  change 3*(outside F x).card + (X.card-1)/4 ≤ 4*hitCount (outside F x) B +
    (u*N.choose 3/(w+1)+u.choose 3*4+w*linkCost 4 N u)
  norm_num only [show 4-1=3 by decide] at h₁ b
  omega

end Four
end Furedi.Small
