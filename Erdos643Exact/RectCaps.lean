module

public import Erdos643Exact.RectFirst
public import Erdos643Exact.RectLast

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Outside sizes after the spectral reduction. -/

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

open Rect
variable {a b c d e g l u z : ℝ}

lemma cap_18 (hn : X.card = 18)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    (outside F x).card ≤ 89 := by
  have hn' : 11 ≤ X.card := by omega
  have g := outside_cap hn' hi hx hu hf hc hm (Q := 320) (by rw [hn]; exact first_18)
  have h0 := range_reduce hn' hi hx hu hf hc hm (L := 90) (Q := 320)
    (by rw [hn]; exact row_90) g
  omega

lemma cap_19 (hn : X.card = 19)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    (outside F x).card ≤ 115 := by
  have hn' : 11 ≤ X.card := by omega
  have g := outside_cap hn' hi hx hu hf hc hm (Q := 431) (by rw [hn]; exact first_19)
  have h0 := range_reduce hn' hi hx hu hf hc hm (L := 116) (Q := 431)
    (by rw [hn]; exact row_116) g
  omega

lemma cap_20 (hn : X.card = 20)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    (outside F x).card ≤ 146 := by
  have hn' : 11 ≤ X.card := by omega
  have g := outside_cap hn' hi hx hu hf hc hm (Q := 570) (by rw [hn]; exact first_20)
  have h0 := range_reduce hn' hi hx hu hf hc hm (L := 147) (Q := 570)
    (by rw [hn]; exact row_147) g
  omega

lemma cap_21 (hn : X.card = 21)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    (outside F x).card ≤ 183 := by
  have hn' : 11 ≤ X.card := by omega
  have g := outside_cap hn' hi hx hu hf hc hm (Q := 740) (by rw [hn]; exact first_21)
  have h0 := range_reduce hn' hi hx hu hf hc hm (L := 184) (Q := 740)
    (by rw [hn]; exact row_184) g
  omega

lemma cap_22 (hn : X.card = 22)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    (outside F x).card ≤ 229 := by
  have hn' : 11 ≤ X.card := by omega
  have g := outside_cap hn' hi hx hu hf hc hm (Q := 959) (by rw [hn]; exact first_22)
  have h0 := range_reduce hn' hi hx hu hf hc hm (L := 575) (Q := 959)
    (by rw [hn]; exact row_575) g
  have h1 := range_reduce hn' hi hx hu hf hc hm (L := 230) (Q := 575)
    (by rw [hn]; exact row_230) (by omega)
  omega

lemma cap_23 (hn : X.card = 23)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    (outside F x).card ≤ 282 := by
  have hn' : 11 ≤ X.card := by omega
  have g := outside_cap hn' hi hx hu hf hc hm (Q := 1222) (by rw [hn]; exact first_23)
  have h0 := range_reduce hn' hi hx hu hf hc hm (L := 733) (Q := 1222)
    (by rw [hn]; exact row_733) g
  have h1 := range_reduce hn' hi hx hu hf hc hm (L := 283) (Q := 733)
    (by rw [hn]; exact row_283) (by omega)
  omega

lemma four_eighteen (hn : X.card = 18)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4) : Centre X 4 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  by_contra g
  have h := four_threshold (by omega) hx hu hf hc hi g
  have e := cap_18 hn (erasure_upper (by omega) hi) hx hu hf hc hm
  have q := outside_eq (by decide) hx hu hc
  rw [hn] at h q
  norm_num [Nat.choose] at h q
  omega

end Four
end Furedi.Small
