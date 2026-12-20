module

public import Erdos643Exact.SingleGroup

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The good incidence estimate with one group per point. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local

lemma group_total (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    ∃ e : ℕ, (∑ a ∈ regular X k F x, (good F x a).card) ≤
        (X.card-1)*((k-1)^2*maxThrough (outside F x) 3) + e ∧
      e^2 ≤ (X.card-1)*((heavy X k F x 2).card^2 * ((exceptional X k F x).card+2)) := by
  let W := regular X k F x
  let H := outside F x
  let d := (k-1)^2*maxThrough H 3
  let A := W.filter fun a => d < (good F x a).card
  have h : ∀ a ∈ A, ∃ b ∈ X.erase x, a ≠ b ∧ (good F x a).card ≤ (through H {a,b}).card :=
    fun _ ha => link_group hk hn hx hu hf (mem_filter.mp ha).2
  have : Nonempty V := ⟨x⟩
  choose! f hf' using h
  let g := fun a => (a,f a)
  let P := A.image g
  have hp : ∀ z ∈ P, Valid X k F x z := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact ⟨(mem_filter.mp ha).1,(hf' a ha).1,(hf' a ha).2.1⟩
  have hw := card_le_card (show W ⊆ X.erase x from regular_sub)
  rw [card_erase_of_mem hx] at hw
  have cp : P.card ≤ X.card-1 := card_image_le.trans ((card_filter_le ..).trans hw)
  refine ⟨∑ z ∈ P, groupExcess H k z,?_,?_⟩
  · have e : ∑ a ∈ W, (good F x a).card ≤ ∑ a ∈ W,
        (d + if d < (good F x a).card then groupExcess H k (g a) else 0) := by
      apply sum_le_sum
      intro a ha
      split
      · rename_i h₁
        have h₂ := (hf' a (mem_filter.mpr ⟨ha,h₁⟩)).2.2
        change _ ≤ d + ((through H {a,f a}).card - d)
        omega
      · omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter] at e
    rw [show P = A.image g from rfl,sum_image (show Set.InjOn g (A : Set V)
      from fun _ _ _ _ he => congrArg Prod.fst he)]
    exact e.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _)
  · apply le_trans (sq_sum_le_card_mul_sum_sq (s := P) (f := groupExcess H k))
    apply Nat.mul_le_mul cp
    apply le_trans _ (joint_sum hk hn hx hu hf hp)
    exact sum_le_sum fun z hz => group_bound hk hn hx hu hf (hp z hz).2.2

lemma no_exception (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (he : exceptional X k F x = ∅) :
    let v := X.card-1
    let p := k-1
    let m := (missing X k F x).card
    ∃ e : ℕ, p*m ≤ v*(p^2*maxThrough (outside F x) 3) + e ∧
      e^2*(X.card-2*k+1)^2 ≤ 8*v*(p*m)^2 := by
  intro v p m
  obtain ⟨e,hg,he'⟩ := group_total hk hn hx hu hf
  have h := regular_bound (by omega) hn hx hu hf
  have h₁ := h.trans (Nat.add_le_add_right hg _)
  rw [regular,he,sdiff_empty,sum_degrees (outside_sub hu)] at h₁
  have h₂ : p*m + m ≤ (outside F x).card*k := by
    rw [← Nat.succ_mul,show p.succ=k by unfold p; omega,mul_comm]
    apply Nat.mul_le_mul_right
    rw [outside_eq (by omega) hx hu hc]
    exact Nat.le_add_right ..
  refine ⟨e,Nat.le_of_add_le_add_right (h₂.trans h₁),?_⟩
  rw [he,card_empty,zero_add] at he'
  have b := heavy_bound (F := F) (X := X) (x := x) (show 1 ≤ 2 by decide) (by omega : 2 ≤ k)
  rw [weight_two,show 2-1=1 by decide,Nat.choose_one_right] at b
  unfold p m v
  linarith only [Nat.mul_le_mul_right ((X.card-2*k+1)^2) he',
    Nat.mul_le_mul_left (X.card-1) (Nat.pow_le_pow_left b 2)]

end Furedi.Small
