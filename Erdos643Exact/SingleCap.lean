module

public import Erdos643Exact.SevenFirst

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A single numerical tightening gives an intersection bound. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

def singleCap (n k h : ℕ) :=
  decide (initial n k < den n k + (n-1)/k) &&
  decide (nextCap n k (initial n k) < lowerQ n k (h+1))

lemma singleCap_sound (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hm : MaxDegree F X x)
    (e : singleCap X.card k h = true) : SmallInter (outside F x) h := by
  simp only [singleCap,Bool.and_eq_true,decide_eq_true_eq] at e
  have g := tighten (by omega) hx hu hf hc (initial_le hk hn hi hu hf hc hx hm) e.1
  have p := g.trans_lt e.2
  rw [lowerQ_eq _ _ (by omega),outside_eq (by omega) hx hu hc] at p
  intro A B ha hb ne
  by_contra! h'
  have h₁ := (weight_mono (X.card-2*k) h').trans
    (weight_le_missing hn hx hu hf ha hb ne rfl (by omega))
  exact p.not_ge (Nat.add_le_add_right h₁ _)

lemma cap_split {l u z : ℕ} (a : ∀ m, l ≤ m → m ≤ u → singleCap m k h = true)
    (b : ∀ m, u+1 ≤ m → m ≤ z → singleCap m k h = true) :
    ∀ m, l ≤ m → m ≤ z → singleCap m k h = true := by
  intro m h h'
  rcases le_or_gt m u with e|e
  · exact a m h e
  exact b m e h'

end Furedi.Small
