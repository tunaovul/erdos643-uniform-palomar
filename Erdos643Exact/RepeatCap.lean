module

public import Erdos643Exact.FiveThirteen

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Reuse the count through a point while the denominator stays positive. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

def repeatCap (n k h : ℕ) : ℕ → ℕ → Bool
  | 0,q => decide (q < lowerQ n k (h+1))
  | j+1,q => decide (q < den n k + (n-1)/k) && repeatCap n k h j (nextCap n k q)

lemma cap_sound_iter {q : ℕ} (hk : 1 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k)
    (hq : (outside F x).card ≤ q)
    (e : repeatCap X.card k h i q = true) : SmallInter (outside F x) h := by
  induction i generalizing q with
  | zero =>
    simp only [repeatCap,decide_eq_true_eq] at e
    have p := hq.trans_lt e
    rw [lowerQ_eq _ _ (by omega),outside_eq hk hx hu hc] at p
    intro A B ha hb ne
    by_contra! h'
    have h₁ := (weight_mono (X.card-2*k) h').trans
      (weight_le_missing hn hx hu hf ha hb ne rfl (by omega))
    exact p.not_ge (Nat.add_le_add_right h₁ _)
  | succ i ih =>
    simp only [repeatCap,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ih (tighten hk hx hu hf hc hq e.1) e.2

lemma iter_start (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k) (hm : MaxDegree F X x)
    (e : repeatCap X.card k h i (initial X.card k) = true) : SmallInter (outside F x) h :=
  cap_sound_iter (by omega) hn hx hu hf hc (initial_le hk hn hi hu hf hc hx hm) e

end Furedi.Small
