module

public import Erdos643Exact.RoundCollision

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! At thirteen points use the rounded collision inequality. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma two_limit (hn : 11 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F)
    (h : (missing X 5 F x).card < weight (X.card-10) 3) :
    SmallInter (outside F x) 2 := by
  intro A B ha hb ne
  by_contra! h'
  exact h.not_ge ((weight_mono _ h').trans (weight_le_missing hn hx hu hf ha hb ne rfl (by omega)))

lemma five_thirteen (hn : X.card = 13) (hi : ∀ i ∈ X, Upper (X.erase i) 5) :
    Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have g := QuadStart.sound (q := 11) (by decide) (by omega) hi hx hu hf hc hm
    (by rw [hn]; exact quad_13)
  have g' := tighten (by decide) hx hu hf hc g (by rw [hn]; decide +kernel)
  rw [hn] at g'
  have l := tighten (by decide) hx hu hf hc
    (g'.trans (by decide +kernel : nextCap 13 5 11 ≤ 8)) (by rw [hn]; decide +kernel)
  rw [hn] at l
  have le := l.trans (by decide +kernel : nextCap 13 5 8 ≤ 7)
  have hq := outside_eq (by decide) hx hu hc
  rw [hn] at hq
  have hs := two_limit (by omega) hx hu hf (by rw [hn]; norm_num [weight,Nat.choose]; omega)
  by_contra! h
  have he := missing_ge_two_weight (by decide) (by omega) hx hu hf hc h
  have ha := narrow_two (by omega) hx hu hf hs
  have hg := distinct_good (by decide) hx hu (fun _ _ g h' ne => (hs g h' ne).trans (by decide))
  rw [sum_degrees (outside_sub hu)] at hg
  have hj := round_collision (by decide) (by omega) hx hu hf
  dsimp only at hj ha
  rw [hn] at he ha hj
  have em : (missing X 5 F x).card = 4 ∨ (missing X 5 F x).card = 5 := by omega
  rcases em with f|f <;> rw [f] at ha hq hg <;> omega

end Furedi.Small
