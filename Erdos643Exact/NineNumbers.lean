module

public import Erdos643Exact.CoverTotal

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Two local tests at rank nine. The variables a and q are in tenths
and hundredths respectively. -/

@[expose] public section

namespace Furedi.Small
variable {t v w a q C m b e d : ℕ}

structure NineTest (t v a q C : ℕ) : Prop where
  space : 100 ≤ v-16
  grow : 20*(v-16)+(6+t)*8*a ≤ a*(v-16)
  third : 16*((6+t).choose t+10*a*64) ≤ 100*C*(6+t).choose t
  fourth : 512*((v-16)*(5+t).choose t+10*a*512) ≤ 100*C*((v-16)*(5+t).choose t)
  error : 80000*v ≤ q^2*(v-16)^2
  main : 100*C*v + q*8*(v-16)^2 < 800*(v-16)^2

lemma NineTest.mono (h : NineTest t w a q C) (hw : w ≤ v) : NineTest t v a q C := by
  have hd := h.space
  have h₁ := h.grow
  have h₂ := h.fourth
  have ha : 20 ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < w-16 by omega)
    exact (Nat.le_add_right ..).trans h₁
  refine ⟨by omega,?_,h.third,?_,?_,?_⟩
  · have h' := Nat.mul_le_mul_right (v-16-(w-16)) ha
    rw [Nat.mul_sub 20 (v-16), Nat.mul_sub a (v-16)] at h'
    have h'' := Nat.mul_le_mul_left a (show w-16 ≤ v-16 by omega)
    omega
  · have h' := Nat.mul_le_mul_right (v-16-(w-16)) h₂
    have h₃ := Nat.mul_le_mul_left (w-16) h₂
    apply Nat.le_of_mul_le_mul_left _ (show 0 < w-16 by omega)
    have he : v-16 = w-16+(v-16-(w-16)) := by omega
    rw [he]
    linarith only [h',h₃,Nat.zero_le (a*(v-16-(w-16)))]
  · rw [mul_comm 80000]
    exact scale_up (show 50 ≤ w-2*8 by omega) hw (by rw [mul_comm]; exact h.error)
  · have hm := h.main
    have h' : v*(100*C*w) + v*(q*8*(w-16)^2) < v*(800*(w-16)^2) := by
      rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left hm (by omega)
    have hq : q*8 ≤ 800 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (w-16)^2 by
        have : 0 < w-16 := by omega
        positivity)
      exact (Nat.le_add_left ..).trans hm.le
    have g : w*(v-16)^2 ≥ v*(w-16)^2 :=
      scale_up (show 50 ≤ w-2*8 by omega) hw le_rfl
    apply Nat.lt_of_mul_lt_mul_left _ (a := w)
    have h'' := Nat.mul_le_mul_right (w*(v-16)^2-v*(w-16)^2) hq
    rw [Nat.mul_sub,Nat.mul_sub,Nat.sub_le_iff_le_add] at h''
    have l := Nat.mul_le_mul_left 800 g
    have eq := Nat.sub_add_cancel l
    linarith only [h',h'',eq]

lemma nine_arith (h : NineTest t v a q C) (hd : d = v-16)
    (hb : b*d^2 ≤ C*m) (he : e^2*d^2 ≤ 8*v*(8*m)^2)
    (hl : 8*m ≤ v*b+e) (hm : 0 < m) : False := by
  subst d
  have hd := h.space
  have h₁ : 100*e ≤ q*(8*m) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < v-16 by omega)
    by_contra! e'
    linarith only [Nat.pow_lt_pow_left e' (by decide : 2 ≠ 0),he,
      Nat.mul_le_mul_right ((8*m)^2) h.error]
  linarith only [Nat.mul_lt_mul_of_pos_right h.main hm,Nat.mul_le_mul_left v hb,
    Nat.mul_le_mul_right ((v-16)^2) h₁,Nat.mul_le_mul_right ((v-16)^2) hl]

lemma nine_short : NineTest 2 140 42 28 450 := by constructor <;> decide +kernel
lemma nine_long : NineTest 1 180 31 24 840 := by constructor <;> decide +kernel

end Furedi.Small
