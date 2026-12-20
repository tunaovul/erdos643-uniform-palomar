module

public import Erdos643Exact.MarkLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combining marking with the mixed-edge count. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

open Local
variable {p v u d w m a : ℕ} {t r : ℝ}


lemma marked_arith (hk : 3 ≤ k) (hv : k ≤ v) (hu : u ≤ v)
    (e : (u:ℝ) ≤ t*v) (h₂ : u*w ≤ 2*(d+2*u.choose (k-1)*k))
    (hd : (v-u-(k-1))*d ≤ u*v.choose (k-1))
    (ha : 1 < (a:ℝ)) (hr : 0 ≤ r)
    (hw : ((a:ℝ)-1)*((k-1:ℕ):ℝ)*v.choose (k-1) ≤ a*(v:ℝ)*w)
    (hd' : (v:ℝ) ≤ r*((v:ℝ)-t*v-((k-1:ℕ):ℝ)))
    (hg : 2*a*(r+2*t^(k-2)*k) < ((a:ℝ)-1)*((k-1:ℕ):ℝ)) :
    u = 0 := by
  have hs : (0:ℝ) < v.choose (k-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₂' := Nat.cast_le (α := ℝ) |>.mpr h₂
  have hd₀ := Nat.cast_le (α := ℝ) |>.mpr hd
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h₂' hd₀
  have g := choose_ratio (show 1 ≤ k-1 by omega) (by omega) hu e
  rw [show k-1-1=k-2 by omega] at g
  have e' : (v:ℝ) ≤ r*((v-u-(k-1):ℕ):ℝ) := by
    have h : (v:ℝ) ≤ ((v-u-(k-1):ℕ):ℝ)+u+((k-1:ℕ):ℝ) := by
      exact_mod_cast (show v ≤ v-u-(k-1)+u+(k-1) by omega)
    exact hd'.trans (mul_le_mul_of_nonneg_left (by linarith) hr)
  by_contra! he
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr (by omega)
  linarith only [mul_le_mul_of_nonneg_left hw hu'.le,
    mul_le_mul_of_nonneg_left h₂' (show 0 ≤ (a:ℝ)*v by positivity),
    mul_le_mul_of_nonneg_left hd₀ (show 0 ≤ 2*(a:ℝ)*r by positivity),
    mul_le_mul_of_nonneg_right e' (show 0 ≤ 2*(a:ℝ)*d by positivity),
    mul_le_mul_of_nonneg_left g (show 0 ≤ 4*(a:ℝ)*k by positivity),
    mul_lt_mul_of_pos_right hg (mul_pos hu' hs)]


lemma marked_test {a : ℕ} {r t : ℝ} (hk : 3 ≤ k) (hn : 2*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hU : ((exceptional X k F x).card:ℝ) ≤ t*((X.card-1:ℕ):ℝ))
    (ha : 1 < (a:ℝ)) (hr : 0 ≤ r) (hw : a*k*(k-2) ≤ X.card-1-1)
    (hd : let v : ℝ := ((X.card-1:ℕ):ℝ)
          v ≤ r*(v-t*v-((k-1:ℕ):ℝ)))
    (hg : 2*a*(r+2*t^(k-2)*k) < ((a:ℝ)-1)*((k-1:ℕ):ℝ)) :
    exceptional X k F x = ∅ := by
  have wi := incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ X.card-1 by omega)
  rw [show k-1-1=k-2 by omega] at wi
  have sw := single_weight hk (by omega : 2*k ≤ X.card-1) hw
  rw [Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at sw
  obtain ⟨_,h⟩ := exceptional_sums (by omega) hn hx hu hf hc hi
  have md := mixed_bound (by omega) (by omega) hx hu hf
  rw [regular,card_sdiff_of_subset exceptional_sub,card_erase_of_mem hx] at md
  have hs := card_le_card (exceptional_sub (F := F) (X := X) (k := k) (x := x))
  rw [card_erase_of_mem hx] at hs
  apply card_eq_zero.mp
  refine marked_arith hk (by omega) hs hU h md ha hr ?_ hd hg
  linarith only [mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg (α := ℝ) (X.card-1)),
    congrArg (fun z : ℝ => (a-1:ℝ)*z) wi]


end Furedi.Small
