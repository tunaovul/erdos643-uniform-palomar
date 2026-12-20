module

public import Erdos643Exact.LocalIter

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Certificate for one interval of allowable maximum intersections. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {v g t q u p b e m : ℕ}

def firstCost (k v t g h : ℕ) := (k-1)^2*localCoeff k v t g h 3
def secondCost (k v t g h : ℕ) := max (2*(k-1)*localCoeff k v t g h 3)
  ((k-1)^3*localCoeff k v t g h 4)

def Cut (k v t g h q : ℕ) : Prop :=
  2 ≤ g ∧ 3 ≤ h ∧ t ≤ 2 ∧ h+t < k ∧ 50 ≤ v-2*(k-1) ∧
  8*localScale^2*v ≤ q^2*(v-2*(k-1))^2 ∧
  min (firstCost k v t g h) (secondCost k v t g h) + q*(k-1) < localScale*(k-1)

lemma cut_false {a : ℕ} (hv : 50 ≤ v-2*p) (hu : v ≤ u)
    (he : 8*localScale^2*v ≤ q^2*(v-2*p)^2)
    (ha : a+q*p < localScale*p)
    (hm : 0 < m) (hb : localScale*u*b ≤ a*m)
    (hl : p*m ≤ u*b+e) (he' : e^2*(u-2*p)^2 ≤ 8*u*(p*m)^2) : False := by
  have h : localScale*e ≤ q*(p*m) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < u-2*p by omega)
    have h := scale_up hv hu (r := 8*localScale^2) (by rw [mul_comm v]; exact he)
    by_contra! g
    linarith only [Nat.pow_lt_pow_left g (by decide : 2 ≠ 0),
      Nat.mul_le_mul_right ((p*m)^2) h,Nat.mul_le_mul_left (localScale^2) he']
  linarith only [Nat.mul_lt_mul_of_pos_right ha hm,h,hb,Nat.mul_le_mul_left localScale hl]

theorem Cut.sound (test : Cut k v t g h q) (hn : v ≤ X.card-1) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (he : exceptional X k F x = ∅) (hs : SmallInter (outside F x) h)
    (hw : weight (X.card-2*k) g ≤ (missing X k F x).card) : False := by
  obtain ⟨hg,hh,ht,cut,hv,err,hb⟩ := test
  have hm : 0 < (missing X k F x).card :=
    lt_of_lt_of_le (show 0 < weight (X.card-2*k) g from Nat.choose_pos (by omega)) hw
  have h₃ := coeff_spec (by omega) (by omega) hn hx hu hf hs cut hg hw
    (by decide : 2 ≤ 3) (by omega) (by omega)
  have h₄ := coeff_spec (by omega) (by omega) hn hx hu hf hs cut hg hw
    (by decide : 2 ≤ 4) (by omega) (by omega)
  have hd : X.card-2*k+1 = X.card-1-2*(k-1) := by omega
  rcases le_total (firstCost k v t g h) (secondCost k v t g h) with f|f
  · rw [min_eq_left f] at hb
    obtain ⟨e,hl,he'⟩ := no_exception (by omega) (by omega) hx hu hf hc he
    rw [hd] at he'
    refine cut_false hv hn err hb hm ?_ hl he'
    unfold firstCost
    linarith only [Nat.mul_le_mul_left ((k-1)^2) h₃]
  · rw [min_eq_right f] at hb
    obtain ⟨e,hl,he'⟩ := cover_incidence (by omega) (by omega) hx hu hf
      (le_max_left ..) (le_max_right ..) hc he
    rw [hd] at he'
    refine cut_false hv hn err hb hm ?_ hl he'
    unfold secondCost
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _),max_mul_of_nonneg _ _ (Nat.zero_le _)]
    apply max_le_max
    · linarith only [Nat.mul_le_mul_left (2*(k-1)) h₃]
    · linarith only [Nat.mul_le_mul_left ((k-1)^3) h₄]

end Furedi.Small
