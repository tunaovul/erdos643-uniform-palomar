module

public import Erdos643Exact.GroupTotal

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Integer endpoint conditions for the local argument. -/

@[expose] public section

namespace Furedi.Small
open Spectral
variable {v w d p f a q g m e b k t : ℕ}

structure LocalTest (v p g f a q : ℕ) : Prop where
  space : 50 ≤ v-2*p
  growth : 2000*(v-2*p)+g*a ≤ a*(v-2*p)
  error : 8000000*v ≤ q^2*(v-2*p)^2
  main : v*p*(10*f+a*p^2) ≤ (999-q)*f*(v-2*p)^2

lemma scale_up {r s : ℕ} (hd : 50 ≤ w-2*p) (hw : w ≤ v)
    (h : w*r ≤ s*(w-2*p)^2) : v*r ≤ s*(v-2*p)^2 := by
  have h₁ : v*(w-2*p) ≤ w*(v-2*p) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm v w]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hw) _
  have h₂ := Nat.mul_le_mul h₁ (Nat.sub_le_sub_right hw (2*p))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
  linarith only [Nat.mul_le_mul_left v h,Nat.mul_le_mul_left s h₂]

lemma LocalTest.mono (h : LocalTest w p g f a q) (hw : w ≤ v) : LocalTest v p g f a q := by
  have hd := h.space
  have ha : 2000 ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < w-2*p by omega)
    exact (Nat.le_add_right ..).trans h.growth
  constructor
  · omega
  · have g' := h.growth
    have h' := Nat.mul_le_mul_right (v-2*p-(w-2*p)) ha
    rw [Nat.mul_sub 2000 (v-2*p),Nat.mul_sub a (v-2*p)] at h'
    have h₁ := Nat.mul_le_mul_left a (show w-2*p ≤ v-2*p by omega)
    omega
  · rw [mul_comm 8000000]
    exact scale_up hd hw (by rw [mul_comm]; exact h.error)
  · rw [mul_assoc v]
    exact scale_up hd hw (by rw [← mul_assoc]; exact h.main)

lemma weight5 {c : ℕ} (hd : 50 ≤ c+1) : 100*(c+1)^2 ≤ weight c 5 := by
  have e := Nat.pow_sub_le_descFactorial (c+4) 4
  rw [Nat.descFactorial_eq_factorial_mul_choose,show c+4+1-4=c+1 by omega,
    show Nat.factorial 4 = 24 by decide] at e
  have h : 2500*(c+1)^2 ≤ (c+1)^4 := by
    rw [show (c+1)^4=(c+1)^2*(c+1)^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 2)
  rw [weight,show c+5-1=c+4 by omega,Nat.choose_symm_add]
  omega

lemma group_contra (ht : LocalTest v p g f a q) (hp : 0 < p) (hf : 0 < f)
    (hm : 0 < m) (hq : q ≤ 999)
    (hb : 1000*((b-1)*f)*(v-2*p)^2 ≤ a*p^2*m)
    (hs : 100*(v-2*p)^2 ≤ m) (hl : p*m ≤ v*(p^2*b)+e)
    (he : e^2*(v-2*p)^2 ≤ 8*v*(p*m)^2) : False := by
  have hd := ht.space
  have h₁ : 1000*e ≤ q*(p*m) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < v-2*p by omega)
    by_contra! e'
    have e'' := Nat.pow_lt_pow_left e' (by decide : 2 ≠ 0)
    linarith only [e'',he,Nat.mul_le_mul_right ((p*m)^2) ht.error]
  have h₂ : 1000*b*f*(v-2*p)^2 ≤ (10*f+a*p^2)*m := by
    have h := Nat.mul_le_mul_right (f*(v-2*p)^2) (show b ≤ b-1+1 by omega)
    linarith only [h,hb,Nat.mul_le_mul_left f hs]
  have h₃ : 1000*v*(p^2*b) ≤ (999-q)*(p*m) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < f*(v-2*p)^2 by
      have : 0 < v-2*p := by omega
      positivity)
    linarith only [Nat.mul_le_mul_left (v*p^2) h₂,Nat.mul_le_mul_right (p*m) ht.main]
  have h₄ := Nat.mul_le_mul_left 1000 hl
  rw [Nat.mul_sub_right_distrib,Nat.le_sub_iff_add_le (Nat.mul_le_mul_right _ hq)] at h₃
  linarith only [h₁,h₃,h₄,Nat.mul_pos hp hm,Nat.mul_le_mul_right (p*m) hq]

end Furedi.Small
