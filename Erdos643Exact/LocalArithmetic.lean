module

public import Erdos643Exact.Threshold

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An integer contradiction for (8.5). The parameters a, b and q
are in thousandths, hundredths and hundredths respectively. -/

@[expose] public section

namespace Furedi.Local
variable {v k p u m s h e g a b q : ℕ}

lemma error_control (hv : 0 < v) (hh : 500*v*h ≤ 1003*p*m)
    (he : e^2 ≤ v*p*(2*(h^2*(u+2)))) (hu : 1000*p*(u+2) ≤ a*v)
    (hq : 20*1003^2*a ≤ 500^2*q^2) :
    100*e ≤ q*p*m := by
  have h₁ := Nat.mul_le_mul_right (p*(u+2)*20) (Nat.pow_le_pow_left hh 2)
  have h₂ := Nat.mul_le_mul_left (20*1003^2*p^2*m^2) hu
  have h₃ := Nat.mul_le_mul_right (v*p^2*m^2) hq
  have h₄ := Nat.mul_le_mul_left (500^2*v*100^2) he
  have h₅ : (100*e)^2 ≤ (q*p*m)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 500^2*v by positivity)
    linarith only [h₁,h₂,h₃,h₄]
  by_contra! h'
  exact h₅.not_gt (Nat.pow_lt_pow_left h' (by decide))

lemma local_contradiction (hp : 31 ≤ p) (hv : 0 < v) (hm : 2 ≤ m)
    (hl : (p*p-3)*m ≤ p*g) (hg : g ≤ v*p*(2*s)+e)
    (hs : v^2*s ≤ 5*k^2*m) (hh : 500*v*h ≤ 1003*p*m)
    (he : e^2 ≤ v*p*(2*(h^2*(u+2)))) (hu : 1000*p*(u+2) ≤ a*v)
    (hb : 1000*k^2 ≤ b*v) (hq : 20*1003^2*a ≤ 500^2*q^2)
    (hbq : b+q ≤ 99) : False := by
  have he' := error_control hv hh he hu hq
  have ht : 100*(v*p*(2*s)) ≤ b*p*m := by
    apply Nat.le_of_mul_le_mul_left _ hv
    linarith only [Nat.mul_le_mul_left p hs,Nat.mul_le_mul_right (p*m) hb]
  have h : 100*g ≤ 99*p*m := by
    linarith only [ht,he',hg,Nat.mul_le_mul_right (p*m) hbq]
  have hp' : 31*31 ≤ p*p := Nat.mul_le_mul hp hp
  have ha : (p*p-3)*m + 3*m = p*p*m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  linarith only [Nat.mul_le_mul_left p h,ha,hl,Nat.mul_le_mul_right m hp',hm]

end Furedi.Local
