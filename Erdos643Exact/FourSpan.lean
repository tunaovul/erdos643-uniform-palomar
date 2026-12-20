module

public import Erdos643Exact.PriceCover
public import Erdos643Exact.BandsSecond

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Range of a maximum degree in a putative rank-four counterexample. -/

@[expose] public section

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

lemma first_le (hn : 9 ≤ X.card) (hu : F ⊆ X.powersetCard 4)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x) :
    first4 X.card ≤ deg F x := by
  have e : ∑ i ∈ X, deg F i ≤ ∑ _i ∈ X, deg F x :=
    sum_le_sum (fun i h => Nat.cast_le (α := ℝ) |>.mp (hm i h))
  rw [sum_degrees hu,sum_const,smul_eq_mul,hc,← target4_eq] at e
  rw [first4, Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

lemma nearMin_le (hn : 33 ≤ n) : nearMin n = (3*fastChoose (n-1) 3+9)/10 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 33]
  rfl

lemma upper_last4 (hn : 24 ≤ X.card) (hb : X.card ≤ 199)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (hm : MaxDegree F X x) (h : ¬ (missing X 4 F x).card ≤ 1) :
    deg F x ≤ last4 X.card := by
  have e : deg F x + (outside F x).card = target4 X.card := by
    rw [target4_eq,← hc]
    exact card_filter_add_card_filter_not _
  rcases le_or_gt 33 X.card with a|a
  · have g := missing_lower hn hb hx hu hf hc hi h
    have c := outside_eq (by decide) hx hu hc
    rw [nearMin_le a] at g
    rw [last4,ite_eq_right (by omega)] 
    rw [target4] at e
    omega
  rcases le_or_gt 32 X.card with b|b
  · have g := missing_lower hn hb hx hu hf hc hi h
    have c := outside_eq (by decide) hx hu hc
    rw [show X.card = 32 by omega] at e g c ⊢
    change deg F x + (outside F x).card = 4502 at e
    change 1408 ≤ _ at g
    change _ ≤ 3087
    omega
  have ind := erasure_upper (show 2*4+2 ≤ X.card by omega) hi
  rcases show X.card = 24 ∨ X.card = 25 ∨ X.card = 26 ∨ X.card = 27 ∨ X.card = 28 ∨ X.card = 29 ∨ X.card = 30 ∨ X.card = 31 by omega with
    t|t|t|t|t|t|t|t
  · have g := max24 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 24 → q > 1381 → d ≤ last4 24 by
      intro d q
      change d + q = 1776 → _ → d ≤ 394
      omega) _ _ e g
  · have g := max25 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 25 → q > 1532 → d ≤ last4 25 by
      intro d q
      change d + q = 2030 → _ → d ≤ 497
      omega) _ _ e g
  · have g := max26 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 26 → q > 1678 → d ≤ last4 26 by
      intro d q
      change d + q = 2306 → _ → d ≤ 627
      omega) _ _ e g
  · have g := max27 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 27 → q > 1820 → d ≤ last4 27 by
      intro d q
      change d + q = 2606 → _ → d ≤ 785
      omega) _ _ e g
  · have g := max28 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 28 → q > 1973 → d ≤ last4 28 by
      intro d q
      change d + q = 2931 → _ → d ≤ 957
      omega) _ _ e g
  · have g := max29 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 29 → q > 2150 → d ≤ last4 29 by
      intro d q
      change d + q = 3283 → _ → d ≤ 1132
      omega) _ _ e g
  · have g := max30 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 30 → q > 2323 → d ≤ last4 30 by
      intro d q
      change d + q = 3661 → _ → d ≤ 1337
      omega) _ _ e g
  · have g := max31 t ind hx hu hf hc hm hi h
    rw [t] at e ⊢
    exact (show ∀ d q : ℕ, d + q = target4 31 → q > 2501 → d ≤ last4 31 by
      intro d q
      change d + q = 4067 → _ → d ≤ 1565
      omega) _ _ e g

end Four
end Furedi.Small
