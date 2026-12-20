module

public import Erdos643Exact.FeeBound

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exclude an entire maximum-degree interval by testing both
endpoints of the affine total. -/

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

def Rates.limit (p : Rates) (n : ℕ) (d e : ℝ) : Prop :=
  p.total n d e + budgetScore n p.scale p.half < p.scale*(12*bound n 4)

structure Rates.Band (p : Rates) (n lo hi : ℕ) (e : ℝ) : Prop where
  valid : p.valid
  upper : baseline n < hi
  excess : ((n-1-1:ℕ):ℝ)*(4*(bound n 4:ℝ)-lo-((n-1:ℕ):ℝ)*baseline n)^2 ≤
    ((n-1:ℕ):ℝ)*(hi-baseline n)*e
  centre : p.fits 0 ((n-3:ℕ):ℝ) p.centre
  start : p.limit n lo e
  finish : p.limit n hi e
  pairs : p.allPairs n lo hi

lemma Rates.Band.inner (h : p.Band n lo hi e) (hl : (lo:ℝ) ≤ d) (hr : d ≤ hi) :
    p.limit n d e := by
  rcases hl.eq_or_lt with eq|a
  · rw [← eq]; exact h.start
  have f := h.start
  have g := h.finish
  unfold Rates.limit Rates.total at f g ⊢
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (a.trans_le hr)).le
  linarith only [mul_le_mul_of_nonneg_left f.le (sub_nonneg.mpr hr),
    mul_lt_mul_of_pos_left g (sub_pos.mpr a)]

lemma Rates.exclude (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (ind : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hm : MaxDegree F X x) (hl : lo ≤ deg F x) (hr : deg F x ≤ hi)
    (h : p.Band X.card lo hi e) : False := by
  have hv := h.valid
  have upper := grand_score hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hu hf
    (fee_swap p X hi F x) (fun _ hy _ hz =>
      fee_bound hn hx hu hf hc ind hm hl hr hv h.centre h.pairs hy hz)
  have l : (lo:ℝ) ≤ degree F x := Nat.cast_le.mpr hl
  have u : degree F x ≤ (hi:ℝ) := Nat.cast_le.mpr hr
  have g := excess_total hx hu hf hc (erasure_upper (by omega) ind) hm
    (c := baseline X.card) (by rw [baseline,hc]) l u
  rw [hc] at g upper
  have gg := g.trans h.excess
  rw [← mul_assoc] at gg
  have le := le_of_mul_le_mul_left gg
    (mul_pos (Nat.cast_pos.mpr (by omega : 0 < X.card-1)) (sub_pos.mpr h.upper))
  have b := fee_sum hx hu hc hv.2.2.2.2.2 le
  have a := h.inner l u
  unfold Rates.limit at a
  linarith only [a,upper,b]

end Four
end Furedi.Small
