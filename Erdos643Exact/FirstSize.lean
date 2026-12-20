module

public import Erdos643Exact.Complement

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The first admissible size for every rank at least six. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

private lemma small_q (hk : 6 ≤ k) {q : ℝ} (hl : 2 ≤ q) (hu : q ≤ 4*k+1)
    (he : (2*q-2) - (2*q-2)^2 * ((2*k+1:ℝ) / N (2*k+1) k) ≤ k+1) : q < k := by
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hp := N_pos (show k ≤ 2*k+1 by omega)
  have imp (b : ℝ) (h : 2*q-2 ≤ 16*(k:ℝ)*b) : (2*q-2)*(1-b) ≤ k+1 := by
    have g : (2*q-2)*((2*k+1:ℝ) / N (2*k+1) k) ≤ b := by
      have hb : 0 ≤ b := by nlinarith
      rw [← mul_div_assoc,div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left (first_N hk) hb,
        mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(k:ℝ)+1 by positivity)]
    linarith only [he,mul_le_mul_of_nonneg_left g (show 0 ≤ 2*q-2 by linarith)]
  have h₁ := imp (1/2) (by linarith)
  have h₂ := imp (1/4) (by linarith)
  linarith

theorem first_size (hk : 6 ≤ k) (hn : X.card = 2*k+1) : Centre X k := by
  intro F hu hf hc
  obtain ⟨x,hx,hmax⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have hi : ∀ i ∈ X, Upper (X.erase i) k := by
    intro i h
    apply upper_double (by omega)
    rw [card_erase_of_mem h]; omega
  have hp := max_outside (by omega) (by omega) hi hu hf hc hx hmax
  have he := improve_outside (by omega) (by omega) (by omega) hu hf hc hx
  have hq := outside_eq (by omega) hx hu hc
  rw [floor_two (by omega) (by omega)] at hq
  have hg : G (2*k+1) k = 2 := by
    rw [G,D_bin (by omega),bin,Nat.choose_one_right,Nat.sub_add_cancel (by omega),
      show 2*k+1-2*k=1 by omega,Nat.choose_one_right,show 2*k+1-k-3=k-2 by omega,
      Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat]
    ring
  rw [hn,hg,Nat.choose_succ_self_right] at hp
  push_cast at hp
  dsimp only at he
  rw [hn,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at he
  have hq' : (outside F x).card < k := by
    have hl : (2:ℝ) ≤ (outside F x).card := by exact_mod_cast
      (show 2 ≤ (outside F x).card by omega)
    exact Nat.cast_lt (α := ℝ) |>.mp (small_q hk hl (by linarith) (he.trans (E_first (by omega))))
  have h := unions_through (by omega) hx hu hf
  rw [hn, Nat.add_sub_cancel, show 2*k-k = k by omega,
    Nat.choose_symm (show 1 ≤ k by omega), Nat.choose_one_right,
    Nat.choose_symm (show 1 ≤ 2*k by omega), Nat.choose_one_right] at h
  let m := (missing X k F x).card
  have hmul := Nat.mul_le_mul_right m (show (outside F x).card+1 ≤ k by omega)
  rw [Nat.mul_sub] at h
  rw [hq] at h hmul
  change (m+2)*k - (m+2)*m ≤ 2*k at h
  rw [Nat.add_mul,Nat.sub_le_iff_le_add] at h
  change (m+2+1)*m ≤ _ at hmul
  change m ≤ 1
  nlinarith

end Furedi.Small
