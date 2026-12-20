module

public import Erdos643Exact.Exceptional

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Control of exceptional sets via the integer inequality on every subset. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Local
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k v p a : ℕ} {x : V}

lemma incidence_ratio (hp : 1 ≤ p) (hv : p ≤ v) :
    (v:ℝ) * ((v-1).choose (p-1) : ℝ) = p * (v.choose p : ℝ) := by
  rw [mul_comm (p:ℝ)]
  exact S_mul hp hv

lemma second_ratio (hp : 2 ≤ p) (hv : p ≤ v) :
    (v:ℝ)^2 * ((v-2).choose (p-2) : ℝ) ≤ (p:ℝ)^2 * (v.choose p : ℝ) := by
  have e := incidence_ratio (show 1 ≤ p-1 by omega) (show p-1 ≤ v-1 by omega)
  rw [show v-1-1 = v-2 by omega, show p-1-1 = p-2 by omega,
    Nat.cast_sub (show 1 ≤ v by omega), Nat.cast_sub (show 1 ≤ p by omega),
    Nat.cast_one] at e
  have h₁ := incidence_ratio (show 1 ≤ p by omega) hv
  have h₂ : (1:ℝ) < v := by exact_mod_cast (show 1 < v by omega)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₂)
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hv)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) (v.choose p)))
  linarith only [h₃,congrArg (fun z : ℝ => z * (v:ℝ)^2) e,
    congrArg (fun z : ℝ => z * v * (p-1:ℝ)) h₁]

lemma single_weight (hk : 3 ≤ k) (hv : 2*k ≤ v) (ha : a*k*(k-2) ≤ v-1) :
    ((a:ℝ)-1) * ((v-1).choose (k-2) : ℝ) ≤ a * (weight (v+1-2*k) (k-1) : ℝ) := by
  have he : weight (v+1-2*k) (k-1) = (v-1-k).choose (k-2) := by
    rw [weight, show v+1-2*k+(k-1)-1 = v-1-k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  have h := choose_delete (v-1) (k-2) k (by omega)
  have e := Nat.add_one_mul_choose_eq (v-1-1) (k-2-1)
  rw [Nat.sub_add_cancel (show 1 ≤ v-1 by omega),
    Nat.sub_add_cancel (show 1 ≤ k-2 by omega)] at e
  have h' : a * (k * (v-1-1).choose (k-2-1)) ≤ (v-1).choose (k-2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < v-1 by omega)
    calc
      _ = a*k * ((v-1) * (v-1-1).choose (k-2-1)) := by ring
      _ = (v-1).choose (k-2) * (a*k*(k-2)) := by rw [e]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha
  have h₁ := Nat.mul_le_mul_left a h
  rw [Nat.mul_add] at h₁
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (h₁.trans (Nat.add_le_add_left h' _))
  push_cast at h₂
  rw [he]
  linarith only [h₂]

private lemma exceptional_linear {u w m : ℕ} {b t κ : ℝ}
    (hp : 2 ≤ p) (hv : p ≤ v) (hκ : 0 ≤ κ)
    (hw : b * ((v-1).choose (p-1) : ℝ) ≤ w) (ht : 2 ≤ κ*(b-t))
    (hc : u*w ≤ 2*m + u*(u-1)*(v-2).choose (p-2))
    (hu : (p:ℝ)*u ≤ t*v) :
    (p:ℝ)*u*(v.choose p : ℝ) ≤ κ*v*m := by
  have hs := incidence_ratio (show 1 ≤ p by omega) hv
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (hc.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le u 1))) _))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h₁
  have h₂ := second_ratio hp hv
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr (by omega)
  have h₃ : (b-t)*((p:ℝ)*u*(v.choose p : ℝ)) ≤ 2*v*(m:ℝ) := by
    apply le_of_mul_le_mul_left _ hv'
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ (u:ℝ)*(v:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg (v:ℝ)),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg (u:ℝ)),
      mul_le_mul_of_nonneg_right hu (show 0 ≤ (p:ℝ)*u*(v.choose p : ℝ) by positivity),
      congrArg (fun z : ℝ => b*u*v*z) hs]
  linarith only [mul_le_mul_of_nonneg_left h₃ hκ,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (p:ℝ)*u*(v.choose p : ℝ) by positivity)]

lemma exceptional_control (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    {b t κ : ℝ} (hκ : 0 ≤ κ) (ht : 2 ≤ κ*(b-t))
    (hw : b * ((X.card-2).choose (k-2) : ℝ) ≤ weight (X.card-2*k) (k-1))
    (hm : κ * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card +
      ((k-1 : ℕ) : ℝ)*S X.card k ≤ t * ((X.card-1 : ℕ) : ℝ) * S X.card k) :
    ((k-1 : ℕ) : ℝ) * (exceptional X k F x).card * S X.card k ≤
      κ * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card := by
  have aux : ∀ U ⊆ exceptional X k F x,
      ((k-1 : ℕ) : ℝ) * U.card * S X.card k ≤
        κ * ((X.card-1 : ℕ) : ℝ) * (missing X k F x).card := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro; simp only [card_empty,Nat.cast_zero,mul_zero,zero_mul]; positivity
    | @insert a U ha ih =>
      intro hs
      have h₁ := ih ((subset_insert _ _).trans hs)
      have h₂ := exceptional_count hk hx hs
      refine exceptional_linear (p := k-1) (v := X.card-1) (w := weight (X.card-2*k) (k-1))
        (by omega) (by omega) hκ ?_ ht ?_ ?_
      · rwa [show X.card-1-1 = X.card-2 by omega,show k-1-1 = k-2 by omega]
      · rwa [show X.card-1-2 = X.card-3 by omega,show k-1-2 = k-3 by omega]
      · rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
        apply le_of_mul_le_mul_right _ (S_pos (show k ≤ X.card by omega))
        linarith only [h₁,hm]
  exact aux _ (Subset.refl _)

end Furedi.Local
