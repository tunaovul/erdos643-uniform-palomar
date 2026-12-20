module

public import Erdos643Exact.TailDegree

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform prices for the two degree regimes. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

def farRates (x a b c : ℝ) : Rates :=
  ⟨1,x/4,3*x/4,11/10,4/25,36/25*x,a*x,b,c/x^2,c/x^2,0⟩

lemma far_valid (hv : 199 ≤ x) : (farRates x a b c).valid := by
  have hx : 0 < x := by linarith
  unfold Rates.valid farRates
  dsimp only
  refine ⟨by norm_num,by positivity,by positivity,by norm_num,?_,le_rfl⟩
  refine ⟨by norm_num,?_,?_,?_,by linarith⟩
  · field_simp; linarith
  · field_simp; linarith
  field_simp
  nlinarith only [hv,sq_nonneg (x-199)]

lemma far_high (hv : 199 ≤ x) (hw : 0 ≤ y) (hy : y ≤ x) (hz : 0 ≤ z)
    (ht : z ≤ 3*x/10) :
    (farRates x a b c).fits y z (68/100*x+34/100*y) := by
  have hx : 0 < x := by linarith
  have g : 0 ≤ x*y := by positivity
  have f : 0 ≤ y*(x-y) := mul_nonneg hw (sub_nonneg.mpr hy)
  have e : 0 ≤ x^2 := sq_nonneg _
  refine ⟨3*x/4+5*y/8,9*x/8+3*y/5,3*x/10,?_,?_,?_,by positivity,Or.inr ⟨ht,?_⟩⟩
  · dsimp [farRates]; linarith
  · simp only [farRates,mul_one,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 11/10)]
    apply max_le <;> linarith
  · simp only [farRates,one_pow,mul_one]
    rw [max_mul_of_nonneg _ _ hz]
    apply max_le
    · nlinarith only [mul_le_mul_of_nonneg_left ht hw,sq_nonneg (6*x-5*y),g]
    nlinarith only [pow_le_pow_left₀ hz ht 2,g,e,sq_nonneg y]
  unfold Rates.test farRates
  dsimp only
  refine ⟨by linarith,by positivity,by positivity,by linarith only [g,f],
    by linarith,Or.inr (Or.inr ?_),by linarith,Or.inl ?_⟩
  · have m : (9*x/8+3*y/5)+(2*(3*x/10)-1+(4-2*y))*1 ≤
        1741/1000*x-14/10*y := by linarith
    apply le_trans (pow_le_pow_left₀ (by linarith) m 2)
    linarith only [e,f,sq_nonneg y,pow_le_pow_left₀ hw hy 2]
  linarith only [g,f,e,hx.le,hw,mul_le_mul_of_nonneg_right hv hx.le]

end Furedi.Small.Four
