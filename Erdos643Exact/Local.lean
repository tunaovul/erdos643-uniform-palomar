module

public import Erdos643Exact.LocalArithmetic

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Proposition 14. Both regimes hold for every k ≥ 32 without a table. -/

@[expose] public section

open Finset
namespace Furedi.Local
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k : ℕ}

private lemma local_finish (hk : 32 ≤ k) (hn : k^3 < X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    {a b q : ℕ} {κ r : ℝ} (hκ : κ ≤ 5/2) (hr : r ≤ 125)
    (hm : 1000*κ*(missing X k F x).card ≤ r*S X.card k)
    (he : ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card * S X.card k ≤
      κ * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card)
    (ha : 2000 * ((k-1 : ℕ) : ℝ) + r * ((X.card-1 : ℕ) : ℝ) ≤ a * ((X.card-1 : ℕ) : ℝ))
    (hb : 1000*k^2 ≤ b*(X.card-1)) (hq : 20*1003^2*a ≤ 500^2*q^2)
    (hbq : b+q ≤ 99) : (missing X k F x).card ≤ 1 := by
  by_contra! h
  have hv := cube_space hk hn
  have hs := S_pos (show k ≤ X.card by omega)
  have hl := good_lower hk hn hx hu hf hc hi hκ
    (by linarith only [hm,mul_le_mul_of_nonneg_right hr hs.le]) he
  obtain ⟨e,hg,he'⟩ := good_upper (by omega) (by omega) hx hu hf
  obtain ⟨ht,hh⟩ := local_bounds hk hn hx hu hf hc h
  apply local_contradiction (by omega) (by omega) h hl hg ht hh he' _ hb hq hbq
  have h' : 1000*((k-1 : ℕ) : ℝ)*((exceptional X k F x).card+2 : ℝ) ≤
      a * ((X.card-1 : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [he,mul_le_mul_of_nonneg_right ha hs.le,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (X.card-1))]
  exact_mod_cast h'

theorem local_I (hk : 32 ≤ k) (hn : k^3 < X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hm : 1000 * ((missing X k F x).card : ℝ) ≤ S X.card k) :
    (missing X k F x).card ≤ 1 := by
  have hv := cube_space hk hn
  refine local_finish hk hn hx hu hf hc hi (a := 5) (b := 50) (q := 25) (r := 3)
    (by norm_num) (by norm_num) ?_ (exceptional_I hk hn hx hm) ?_ ?_ (by decide) (by decide)
  · linarith only [hm,Nat.cast_nonneg (α := ℝ) (missing X k F x).card]
  · exact_mod_cast (show 2000*(k-1)+3*(X.card-1) ≤ 5*(X.card-1) by omega)
  · have h : 32*k^2 ≤ k^3 := by
      rw [show k^3 = k*k^2 by ring]
      exact Nat.mul_le_mul_right _ hk
    omega

theorem local_II (hk : 32 ≤ k) (hn : farLimit k ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hm : 20 * (k:ℝ) * (missing X k F x).card ≤ 33 * S X.card k) :
    (missing X k F x).card ≤ 1 := by
  have hv := far_space_strong hk hn
  refine local_finish hk (far_space hk hn).2 hx hu hf hc hi
    (a := 119) (b := 1) (q := 98) (r := 593/5)
    (by norm_num) (by norm_num) ?_ (exceptional_II hk hn hx hm) ?_ (by simpa)
    (by decide) (by decide)
  · have h : (32:ℝ) ≤ k := by exact_mod_cast hk
    have h₀ := Nat.cast_nonneg (α := ℝ) (missing X k F x).card
    linarith only [hm,h₀,mul_le_mul_of_nonneg_right h h₀]
  · have h : 32*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
    have e : 5000*((k-1 : ℕ) : ℝ) ≤ ((X.card-1 : ℕ) : ℝ) := by
      exact_mod_cast (show 5000*(k-1) ≤ X.card-1 by omega)
    norm_num
    linarith only [e]

end Furedi.Local
