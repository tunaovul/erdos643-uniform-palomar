module

public import Erdos643Exact.PriceLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combine consecutive certified degree bands. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

def Prices.ok (p : Prices) (n lo hi : ℕ) (shape : Shape) :=
  p.valid && room n lo hi && p.limitOK n lo (excess4 n lo hi) &&
    p.limitOK n hi (excess4 n lo hi) && p.fit (n-1) 0 (n-3) p.centre &&
    p.rows n lo hi shape

def Covered (n lo hi : ℕ) :=
  ∀ d : ℕ, lo ≤ d → d ≤ hi →
    ∃ (p : Rates) (i j : ℕ) (e : ℝ), i ≤ d ∧ d ≤ j ∧ p.Band n i j e

lemma Covered.join (h₁ : Covered n lo k) (h₂ : Covered n (k+1) hi) :
    Covered n lo hi := by
  intro d a b
  rcases le_or_gt d k with le|lt
  · exact h₁ d a le
  exact h₂ d lt b

lemma certify (p : Prices) (shape : Shape) (h : p.ok n lo hi shape = true) :
    Covered n lo hi := by
  intro d l u
  simp only [Prices.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hv,g⟩,a⟩,b⟩,c⟩,r⟩ := h
  obtain ⟨v,t⟩ := Prices.valid_sound hv
  obtain ⟨hn,f,m,hb,hx⟩ := room_sound g
  refine ⟨p.rates,lo,hi,excess4 n lo hi,l,u,v,hb,hx,?_,Prices.limit_sound v hn
    (f.trans m) a,Prices.limit_sound v hn m b,Prices.rows_sound v t r⟩
  simpa only [Nat.cast_zero,Prices.rates] using Prices.fit_sound v t c le_rfl

def first4 (n : ℕ) := (4*target4 n+n-1)/n
def last4 (n : ℕ) :=
  if n ≤ 32 then [394,497,627,785,957,1132,1337,1565,3087].getD (n-24) 0
  else 7*fastChoose (n-1) 3/10

end Furedi.Small.Four

