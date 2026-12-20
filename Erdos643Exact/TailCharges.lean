module

public import Erdos643Exact.TailAvoid

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Pointwise price bounds over the two ranges of maximum degree. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted
variable {n v u j w d t h lo hi P Q : ℕ}
variable {a b c r x y z s A R L : ℝ}

lemma high_pairs (hn : 200 ≤ n) (hl : 41*(n-1).choose 3 ≤ 100*lo) :
    (farRates (n-1:ℕ) (68/100) (34/100) 0).allPairs n lo hi := by
  intro w h P Q g
  have hv : 199 ≤ n-1 := by omega
  have hu : (199:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast hv
  have hw : (w:ℝ) ≤ (n-1:ℕ) := Nat.cast_le.mpr (g.left.trans (by omega))
  have ht : (h:ℝ) ≤ 3*((n-1:ℕ):ℝ)/10 := by
    by_contra! e
    have f := force_bound hv e
    have a := Nat.cast_le (α := ℝ) |>.mpr hl
    have b := Nat.cast_le (α := ℝ) |>.mpr g.cost
    push_cast at a b
    linarith only [f,a,b]
  refine ⟨_,?_,far_high hu (by positivity) hw (by positivity) ht⟩
  simp [Rates.price,farRates]

lemma peak_pay (hn : 200 ≤ n) (hl : 100*hi ≤ 41*(n-1).choose 3)
    (hw : w ≤ n-3) (hp : bound n 4+w ≤ P+Q+hi+avoidCap n w)
    (he : 3*((n-1:ℕ):ℝ)/5 ≤ (w:ℝ)) :
    let x := ((n-1:ℕ):ℝ)
    36/25*w ≤ 864/1000*x+12/x^2*P+12/x^2*Q := by
  intro x
  have hv : 199 ≤ n-1 := by omega
  have hx : 199 ≤ x := by unfold x; exact_mod_cast hv
  have hx' : 0 < x := by linarith
  have hy : (w:ℝ) ≤ x := Nat.cast_le.mpr (by omega)
  have a : (n-1).choose 3 ≤ P+Q+hi+avoidCap n w :=
    le_trans (show _ ≤ bound n 4+w by change (n-1).choose 3 ≤ (n-1).choose 3+(n-1)/4+w; omega) hp
  have b := Nat.cast_le (α := ℝ) |>.mpr a
  have c := Nat.cast_le (α := ℝ) |>.mpr hl
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at b c
  have e := avoid_poly hn hw he
  have f := bin3_ge hv
  change (avoidCap n w:ℝ) ≤ x^3/24+(x-w)*x^2/10 at e
  change 164/1000*x^3 ≤ _ at f
  field_simp
  linarith only [b,c,e,f,mul_le_mul_of_nonneg_right hy (sq_nonneg x),show 0 ≤ x^3 by positivity]

lemma low_pairs (hn : 200 ≤ n) (hh : 100*hi ≤ 41*(n-1).choose 3) :
    (farRates (n-1:ℕ) (864/1000) 0 12).allPairs n lo hi := by
  intro w h P Q g
  let x := ((n-1:ℕ):ℝ)
  have hv : 199 ≤ x := by unfold x; exact_mod_cast (show 199 ≤ n-1 by omega)
  have a := max_le g.left g.right
  have b : (max (w:ℝ) h) ≤ x := by
    rw [← Nat.cast_max]
    exact Nat.cast_le.mpr (by omega)
  rcases le_total (3*x/5) (max (w:ℝ) h) with e|e
  · rw [← Nat.cast_max] at e
    refine ⟨_,?_,far_low hv e (by rwa [Nat.cast_max]) (by rw [Nat.cast_max]) (by positivity)⟩
    simpa [Rates.price,farRates,x] using peak_pay hn hh a g.peak e
  refine ⟨_,?_,far_low hv le_rfl (by linarith) e (by positivity)⟩
  simp only [Rates.price,farRates,zero_mul,add_zero]
  change 36/25*(3*x/5) ≤ 864/1000*x+12/x^2*P+12/x^2*Q
  linarith only [show 0 ≤ 12/x^2*P by positivity,show 0 ≤ 12/x^2*Q by positivity]

end Furedi.Small.Four
