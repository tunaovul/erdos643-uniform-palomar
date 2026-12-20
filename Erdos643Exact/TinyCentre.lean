module

public import Erdos643Exact.TinyStarts

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The first sizes at ranks four and five. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

lemma first_erase (hk : 1 ≤ k) (hn : X.card = 2*k+1) :
    ∀ i ∈ X, Upper (X.erase i) k := by
  intro i h
  apply upper_double hk
  rw [card_erase_of_mem h]; omega

lemma centre_9 (hn : X.card = 9) : Centre X 4 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have g := QuadStart.sound (q := 3) (by decide) (by omega)
    (first_erase (by decide) (by omega)) hx hu hf hc hm (by rw [hn]; exact quad_9)
  have h := outside_eq (by decide) hx hu hc
  rw [hn] at h
  omega

lemma centre_11 (hn : X.card = 11) : Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have g := QuadStart.sound (q := 4) (by decide) (by omega)
    (first_erase (by decide) (by omega)) hx hu hf hc hm (by rw [hn]; exact quad_11)
  have h := outside_eq (by decide) hx hu hc
  have g' := tighten (by decide) hx hu hf hc g (by rw [hn]; decide +kernel)
  rw [hn] at g' h
  have e := g'.trans (by decide +kernel : nextCap 11 5 4 ≤ 3)
  omega

lemma centre_12 (hn : X.card = 12) (hi : ∀ i ∈ X, Upper (X.erase i) 5) : Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have g := QuadStart.sound (q := 7) (by decide) (by omega)
    hi hx hu hf hc hm (by rw [hn]; exact quad_12)
  have h := outside_eq (by decide) hx hu hc
  have g' := tighten (by decide) hx hu hf hc g (by rw [hn]; decide +kernel)
  rw [hn] at g' h
  have e := g'.trans (by decide +kernel : nextCap 12 5 7 ≤ 5)
  have l := tighten (by decide) hx hu hf hc e (by rw [hn]; decide +kernel)
  rw [hn] at l
  have le := l.trans (by decide +kernel : nextCap 12 5 5 ≤ 4)
  by_contra! a
  have g₀ := missing_ge_two_weight (by decide) (by omega) hx hu hf hc a
  rw [hn] at g₀
  omega

end Furedi.Small
