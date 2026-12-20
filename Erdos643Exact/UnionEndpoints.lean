module

public import Erdos643Exact.CrossSharp

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The concave quadratic from counting disjoint unions through x. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a b d m r p q : ℝ}

lemma union_endpoints (hs : 0 < s) (hd : d*s ≤ q) (h₀ : 0 < d)
    (_hp : 0 ≤ p) (hr : p ≤ r*s)
    (h : m*(q-m) ≤ p*q) (ha : a*s ≤ m) (hb : m ≤ b*s)
    (h₁ : r*d < a*(d-a)) (h₂ : r*d < b*(d-b)) : False := by
  have hi : d*p ≤ r*d*s := by linarith only [mul_le_mul_of_nonneg_right hr h₀.le]
  have hl : p ≤ m := by
    apply le_of_mul_le_mul_left _ h₀
    linarith only [hi,mul_lt_mul_of_pos_right h₁ hs,mul_le_mul_of_nonneg_left ha h₀.le,
      mul_nonneg (sq_nonneg a) hs.le]
  have h' : 0 < (d-a-b)*m+(a*b-r*d)*s := by
    rcases le_total 0 (d-a-b) with e|e
    · linarith only [mul_le_mul_of_nonneg_left ha e,mul_lt_mul_of_pos_right h₁ hs]
    · linarith only [mul_le_mul_of_nonpos_left hb e,mul_lt_mul_of_pos_right h₂ hs]
  linarith only [mul_pos h' hs,h,mul_le_mul_of_nonneg_right hi hs.le,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hl)]

lemma union_drop (hk : 1 ≤ k) (hn : 2*k ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hd : d*S X.card k ≤ D X.card k) (h₀ : 0 < d) (hr : P X.card k ≤ r*S X.card k)
    (hb : b*S X.card k ≤ degree F x)
    (h₁ : r*d < a*(d-a)) (h₂ : r*d < (1-b)*(d-(1-b))) :
    ((missing X k F x).card:ℝ) ≤ a*S X.card k := by
  have e := degree_outside F x
  rw [outside_eq hk hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
  by_contra! g
  exact union_endpoints (S_pos (by omega)) hd h₀ (P_pos hk (by omega)).le hr
    (missing_mul hk hx hu hf hc) g.le (by linarith only [hb,e]) h₁ h₂

lemma binom_upper {i j : ℕ} (hn : i ≤ n) (hn' : 0 < n)
    (ha : ((n:ℝ)-i) ≤ a*n) (hb : a^j ≤ b) :
    ((n-i).choose j:ℝ) ≤ b*(n.choose j:ℝ) := by
  apply (Local.fraction_choose (Nat.sub_le ..) hn').trans
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (Nat.cast_pos.mpr hn')).mpr (by rwa [Nat.cast_sub hn])) _

end Furedi.Small
