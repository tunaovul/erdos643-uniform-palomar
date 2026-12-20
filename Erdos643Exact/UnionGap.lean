module

public import Erdos643Exact.HeavyTest

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Two applications of the count of unions containing the centre. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma missing_mul (hk : 1 ≤ k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k) :
    let m := ((missing X k F x).card:ℝ)
    m * (D X.card k - m) ≤ P X.card k * D X.card k := by
  intro m
  have h := unions_through hk hx hu hf
  rw [outside_eq hk hx hu hc] at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans h)
  rw [Nat.cast_mul,← P_mul hk] at h'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h'
  rw [sub_le_iff_le_add]
  unfold D m
  exact_mod_cast (show ∀ a b : ℕ, a ≤ a-b+b by omega) _ _

lemma spectral_boost (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X)
    (hmax : MaxDegree F X x)
    (hr : R X.card k * D X.card k + 1.5*P X.card k ≤ D X.card k) :
    ((missing X k F x).card:ℝ) ≤ 3*P X.card k := by
  let m := ((missing X k F x).card:ℝ)
  have hd := D_pos (show 2*k ≤ X.card by omega)
  have hp := P_pos (show 1 ≤ k by omega) (show k+1 ≤ X.card by omega)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have h := max_outside_R hk hn hi hu hf hc hx hmax
  rw [outside_eq (by omega) hx hu hc,Nat.cast_add] at h
  have h₁ : m + 1.5*P X.card k ≤ D X.card k := by
    unfold m
    linarith only [h,hr,Nat.cast_nonneg (α := ℝ) ((X.card-1)/k)]
  have g : m * (D X.card k - m) ≤ P X.card k * D X.card k :=
    missing_mul (by omega) hx hu hf hc
  have h₂ : 1.5*m ≤ D X.card k := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [g,mul_le_mul_of_nonneg_left h₁ hm]
  change m ≤ _
  apply le_of_mul_le_mul_right _ hd
  linarith only [g,mul_le_mul_of_nonneg_left h₂ hm]

lemma union_gap {a b : ℝ} (hk : 1 ≤ k) (hn : 2*k ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hc : F.card = bound X.card k)
    (ha : a*S X.card k ≤ ((missing X k F x).card:ℝ))
    (hb : ((missing X k F x).card:ℝ) ≤ b*S X.card k)
    (hd : b*S X.card k < D X.card k)
    (hp : P X.card k < a*(D X.card k-b*S X.card k)) : False := by
  have hs := S_pos (show k ≤ X.card by omega)
  have hp' := P_pos hk (show k+1 ≤ X.card by omega)
  have g := missing_mul hk hx hu hf hc
  have hd' : D X.card k ≤ S X.card k :=
    Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le ..))
  dsimp only at g
  linarith only [g,mul_le_mul ha (sub_le_sub_left hb (D X.card k))
      (sub_nonneg.mpr hd.le) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hd' hp'.le,mul_lt_mul_of_pos_right hp hs]

end Furedi.Small
