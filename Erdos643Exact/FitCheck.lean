module

public import Erdos643Exact.RateCheck

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An upper bound for the off-centre peak may be used for
any number of columns at a fixed degree w. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

variable {p : Prices}

lemma Prices.fit_sound (hv : p.rates.valid) (hp : 0 < p.pair)
    (he : p.fit v w h L = true) (hi : i ≤ h) :
    p.rates.fits w i L := by
  have hg : (i:ℝ) ≤ h := Nat.cast_le.mpr hi
  have em := max_le_max (le_refl (w:ℝ)) hg
  obtain ⟨b,t,c⟩ := p.floor_sound hv hp w h
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left em hv.2.2.2.1.le) hv.1.le
  have f := mul_le_mul_of_nonneg_right (mul_le_mul em hg (by positivity) (by positivity))
    (sq_nonneg p.rates.scale)
  simp only [Prices.fit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with g|⟨g,hg'⟩
  · obtain ⟨R,hr⟩ := Prices.check_sound g
    refine ⟨_,R,(max (max w h) (v/4):ℕ),b,e.trans t,f.trans c,by positivity,Or.inl ⟨?_,?_⟩⟩
    · exact em.trans (by exact_mod_cast (le_max_left (max w h) (v/4)))
    simpa using hr
  obtain ⟨R,hr⟩ := Prices.check_sound hg'
  refine ⟨_,R,(max h (v/4):ℕ),b,e.trans t,f.trans c,by positivity,Or.inr ⟨?_,?_⟩⟩
  · exact hg.trans (by exact_mod_cast (le_max_left h (v/4)))
  rw [Nat.cast_sub g,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hr
  exact hr

lemma Prices.whole (hv : p.rates.valid) (hp : 0 < p.pair)
    (he : p.check (p.floor h h) (max h (v/4)) 0 0 L = true)
    (hi : max w i ≤ h) :
    p.rates.fits w i L := by
  obtain ⟨b,t,c⟩ := p.floor_sound hv hp h h
  rw [max_self] at t c
  have m : max (w:ℝ) i ≤ h := by exact_mod_cast hi
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m hv.2.2.2.1.le) hv.1.le
  have f := mul_le_mul_of_nonneg_right
    (mul_le_mul m ((le_max_right ..).trans m) (by positivity) (by positivity))
    (sq_nonneg p.rates.scale)
  obtain ⟨R,hr⟩ := Prices.check_sound he
  refine ⟨_,R,(max h (v/4):ℕ),b,e.trans t,f.trans c,by positivity,Or.inl ⟨?_,?_⟩⟩
  · exact m.trans (Nat.cast_le.mpr (le_max_left ..))
  simpa using hr

end Furedi.Small.Four
