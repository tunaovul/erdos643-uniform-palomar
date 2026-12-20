module

public import Erdos643Exact.MixedExact

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Eliminate exceptional points from a bound on their number. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local

lemma exceptional_exact (hk : 4 ≤ k) (hn : 2*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    let U := exceptional X k F x
    let W := regular X k F x
    let h := U.card * weight (X.card-2*k) (k-1)
    h ≤ 2 * ((k-1) * (missing X k F x).card) ∧
    h ≤ 2 * ((∑ a ∈ U, deg (mixed (outside F x) W) a) + U.card.choose (k-1) * k) := by
  intro U W h
  let H := outside F x
  have hs : U ⊆ X.erase x := exceptional_sub
  have hh : H ⊆ (X.erase x).powersetCard k := outside_sub hu
  have h₁ : h ≤ 2 * (∑ a ∈ U, deg (missing X k F x) a) := by
    rw [mul_sum]
    apply le_trans (b := ∑ _a ∈ U, weight (X.card-2*k) (k-1)) (by simp [h])
    apply sum_le_sum
    intro a ha
    have hw := (mem_filter.mp (mem_filter.mp ha).2).2
    simpa [through,deg] using hw
  constructor
  · apply h₁.trans
    apply Nat.mul_le_mul_left
    rw [hits,mul_comm]
    apply sum_le_card_nsmul
    intro A ha
    obtain ⟨_,ca,xa⟩ := mem_star.mp (mem_missing.mp ha).1
    have se : U ∩ A ⊆ A.erase x := fun _ hy =>
      mem_erase.mpr ⟨(mem_erase.mp (hs (mem_inter.mp hy).1)).1,(mem_inter.mp hy).2⟩
    exact (card_le_card se).trans (by rw [card_erase_of_mem xa,ca])
  apply h₁.trans
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum fun _ ha => missing_degree (by omega) (by omega) (erasure_upper hn hi)
    hu hf hc hx (hs ha))
  have hp : inside H U ⊆ U.powersetCard k := fun A ha =>
    mem_powersetCard.mpr ⟨(mem_inside.mp ha).2,
      (mem_powersetCard.mp (hh (mem_inside.mp ha).1)).2⟩
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right k (pure_one hk hx hu hf hi hs)) _)
  rw [← sum_degrees hp,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro A hA
  obtain ⟨hA,aa⟩ := mem_filter.mp hA
  by_cases h : A ⊆ U
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_inside.mpr ⟨hA,h⟩,aa⟩)
  obtain ⟨b,ba,bu⟩ := not_subset.mp h
  have bw : b ∈ W := mem_sdiff.mpr ⟨(mem_powersetCard.mp (hh hA)).1 ba,bu⟩
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hA,b,mem_inter.mpr ⟨ba,bw⟩⟩,aa⟩)



lemma single_sharp {t r a : ℝ} {v u d w : ℕ}
    (hk : 4 ≤ k) (hv : k ≤ v) (hu : u ≤ v)
    (h₂ : u*w ≤ 2*(d+u.choose (k-1)*k))
    (hd : (v-u+1)*d ≤ u*v.choose (k-1))
    (hw : 2*a*(v.choose (k-1):ℝ) ≤ (v:ℝ)*w) (hr : 0 ≤ r)
    (e : (u:ℝ) ≤ t*v) (hd' : 1 ≤ r*(1-t))
    (hg : r+t^(k-2)*k < a) :
    u = 0 := by
  have hs : (0:ℝ) < v.choose (k-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₂' := Nat.cast_le (α := ℝ) |>.mpr h₂
  have hd₀ := Nat.cast_le (α := ℝ) |>.mpr hd
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h₂' hd₀
  have g := choose_ratio (show 1 ≤ k-1 by omega) (by omega) hu e
  rw [show k-1-1=k-2 by omega] at g
  have e' : (v:ℝ) ≤ r*(((v-u:ℕ):ℝ)+1) := by
    have h : (v:ℝ) ≤ (((v-u:ℕ):ℝ)+1)+u := by exact_mod_cast (show v ≤ v-u+1+u by omega)
    linarith only [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) v),
      mul_le_mul_of_nonneg_left e hr,mul_le_mul_of_nonneg_left h hr]
  by_contra! he
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  linarith only [mul_le_mul_of_nonneg_left hw hu'.le,
    mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α := ℝ) v),
    mul_le_mul_of_nonneg_left hd₀ hr,
    mul_le_mul_of_nonneg_right e' (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) k),
    mul_lt_mul_of_pos_right hg (mul_pos hu' hs)]

end Furedi.Small
