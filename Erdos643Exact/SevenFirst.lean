module

public import Erdos643Exact.CollisionFinish

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank seven, the first deletion beyond n=15. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma seven_sixteen (hn : X.card = 16) (hi : ∀ i ∈ X, Upper (X.erase i) 7) :
    Centre X 7 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have h := initial_le (by decide) (by omega) hi hu hf hc hx hm
  rw [hn] at h
  have h₁ : (outside F x).card ≤ 33 := h.trans (by decide +kernel)
  have h₂ := improve_outside (by decide) (by omega) (by omega) hu hf hc hx
  dsimp only at h₂
  rw [hn] at h₂
  have h₃ : E 16 7 ≤ 15 := by
    rw [E,M_eq,G,S,D]
    simp only [← fastChoose_eq]
    norm_num [fastChoose,Nat.descFactorial,Nat.factorial]
  have e : (16:ℝ)/N 16 7 ≤ 1/700 := by
    rw [N,← fastChoose_eq,show fastChoose 16 7=11440 by decide +kernel]
    norm_num
  have h₄ : (outside F x).card ≤ 12 := by
    by_contra! g
    have p : (13:ℝ) ≤ (outside F x).card := by exact_mod_cast (show 13 ≤ (outside F x).card by omega)
    have q : ((outside F x).card:ℝ) ≤ 33 := by exact_mod_cast h₁
    have r := pow_le_pow_left₀ (by linarith : 0 ≤ 2*((outside F x).card:ℝ)-2)
      (by linarith : 2*((outside F x).card:ℝ)-2 ≤ 64) 2
    norm_num only [Nat.cast_ofNat] at h₂
    linarith only [h₂,h₃,p,r,mul_le_mul_of_nonneg_left e (sq_nonneg (2*((outside F x).card:ℝ)-2))]
  have h₅ := tighten (by decide) hx hu hf hc h₄ (by rw [hn]; decide +kernel)
  rw [hn] at h₅
  have h₆ := tighten (by decide) hx hu hf hc
    (h₅.trans (by decide +kernel : nextCap 16 7 12 ≤ 5)) (by rw [hn]; decide +kernel)
  rw [hn] at h₆
  have h₇ := h₆.trans (by decide +kernel : nextCap 16 7 5 ≤ 4)
  by_contra! h₈
  have h' := missing_ge_two_weight (by decide) (by omega) hx hu hf hc h₈
  rw [outside_eq (by decide) hx hu hc] at h₇
  omega

end Furedi.Small

