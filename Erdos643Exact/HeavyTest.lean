module

public import Erdos643Exact.SmallHeavy

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Applying the sufficient criterion in the induction. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local

lemma heavy_test {a : ℕ} {M r t : ℝ} (hk : 3 ≤ k) (hn : 2*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hm : ((missing X k F x).card:ℝ) ≤ M*S X.card k)
    (ha : 1 < (a:ℝ)) (hr : 0 ≤ r) (hw : a*k*(k-2) ≤ X.card-1-1)
    (ht : 2*a*M ≤ ((a:ℝ)-1)*t)
    (hd : let v : ℝ := ((X.card-1:ℕ):ℝ)
          v ≤ r*(v-t*v-((k-1:ℕ):ℝ)))
    (hg : 2*a*(r+2*t^(k-2)*k) < ((a:ℝ)-1)*((k-1:ℕ):ℝ)) :
    exceptional X k F x = ∅ := by
  have wi := incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ X.card-1 by omega)
  rw [show k-1-1=k-2 by omega] at wi
  have sw := single_weight hk (by omega : 2*k ≤ X.card-1) hw
  rw [Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at sw
  obtain ⟨g,h⟩ := exceptional_sums (by omega) hn hx hu hf hc hi
  have md := mixed_bound (by omega) (by omega) hx hu hf
  rw [regular,card_sdiff_of_subset exceptional_sub,card_erase_of_mem hx] at md
  have hs := card_le_card (exceptional_sub (F := F) (X := X) (k := k) (x := x))
  rw [card_erase_of_mem hx] at hs
  apply card_eq_zero.mp
  refine heavy_arith hk (by omega) hs g h md ha hr ?_ hm ht hd hg
  linarith only [mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg (α := ℝ) (X.card-1)),
    congrArg (fun z : ℝ => (a-1:ℝ)*z) wi]

lemma eight_finish (hn : 111 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 8) (hf : Admissible F) (hc : F.card = bound X.card 8)
    (hi : ∀ Z ⊆ X, 17 ≤ Z.card → Z.card < X.card → Upper Z 8)
    (hm : ((missing X 8 F x).card:ℝ) ≤ 0.05*S X.card 8 ∨
      (((missing X 8 F x).card:ℝ) ≤ 0.25*S X.card 8 ∧ 601 ≤ X.card)) :
    (missing X 8 F x).card ≤ 1 := by
  apply local_finish (by decide) (by decide) hx hu hf hc _ (by simp; omega)
  rcases hm with hm|⟨hm,h⟩
  · apply heavy_test (a := 2) (t := 0.2) (r := 1.4) (by decide) (by omega) hx hu hf hc hi hm
      (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
    norm_num
    linarith only [show 110 ≤ ((X.card-1:ℕ):ℝ) by exact_mod_cast (show 110 ≤ X.card-1 by omega)]
  · apply heavy_test (a := 12) (t := 0.56) (r := 2.4) (by decide) (by omega) hx hu hf hc hi hm
      (by norm_num) (by norm_num) (by omega) (by norm_num) _ (by norm_num)
    norm_num
    linarith only [show 600 ≤ ((X.card-1:ℕ):ℝ) by exact_mod_cast (show 600 ≤ X.card-1 by omega)]

end Furedi.Small
