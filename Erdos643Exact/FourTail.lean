module

public import Erdos643Exact.TailLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank four from size 200 onward. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

variable {p : Rates} {lo hi P Q : ℕ}

lemma far_contra {a b c : ℝ} (hn : 200 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hm : MaxDegree F X x)
    (pairs : (farRates (X.card-1:ℕ) a b c).allPairs X.card (deg F x) (deg F x))
    (price : ∀ e, (farRates (X.card-1:ℕ) a b c).limit X.card (degree F x) e) :
    False := by
  let p := farRates (X.card-1:ℕ) a b c
  have h : (199:ℝ) ≤ (X.card-1:ℕ) := by
    exact_mod_cast (show 199 ≤ X.card-1 by omega)
  have hv : p.valid := far_valid h
  have z : max (0:ℝ) ((X.card-3:ℕ):ℝ) ≤ (X.card-1:ℕ) :=
    max_le (by positivity) (Nat.cast_le.mpr (by omega))
  have centre : p.fits 0 ((X.card-3:ℕ):ℝ) p.centre :=
    far_low h (by linarith) le_rfl z (by positivity)
  have upper := grand_score hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hu hf
    (fee_swap p X (deg F x) F x) (fun _ hy _ hz =>
      fee_bound (by omega) hx hu hf hc hi hm le_rfl le_rfl hv centre pairs hy hz)
  rw [hc] at upper
  let e := across (X.erase x) (over F (baseline X.card) (deg F x))
  have f := fee_sum (hi := deg F x) (e := e) hx hu hc hv.2.2.2.2.2 le_rfl
  have g : p.limit X.card (degree F x) e := price e
  unfold Rates.limit at g
  linarith only [upper,f,g]

theorem four_tail (hn : 200 ≤ X.card)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4) : Centre X 4 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  by_contra g
  have d := tail_degree hn hx hu hf hc hi g
  rcases le_total (100*deg F x) (41*(X.card-1).choose 3) with a|a
  · refine far_contra hn hx hu hf hc hi hm (low_pairs hn a) fun e =>
      low_limit hn (degree_nonneg ..) ?_
    apply Nat.cast_le (α := ℝ) |>.mpr
    rw [← hc]
    exact card_filter_le .. 
  refine far_contra hn hx hu hf hc hi hm (high_pairs hn a) fun e =>
    high_limit hn ?_
  change 10*(deg F x:ℝ) ≤ _
  exact_mod_cast d

#print axioms four_tail
end Four
end Furedi.Small
