module

public import Erdos643Exact.BandsFirst

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Restrictions on the maximum degree for n=28..31. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

open Rect
variable {a b c d e g l u z : ℝ}

set_option maxHeartbeats 1200000
lemma band28_870 : Band 27 870 1421 := by
  refine ⟨0.05637,0.10889,4851,59.76,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma band28_1421 : Band 27 1421 1973 := by
  refine ⟨0.39079,0.10889,4851,42.24,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max28 (hn : X.card = 28)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 1973 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 1421) (Q := 1973)
    (by rw [hn]; exact band28_1421) (by omega)
  have z1 := band_reduce (by omega) hi hx hu hf hc hm (L := 870) (Q := 1421)
    (by rw [hn]; exact band28_870) (by omega)
  omega

lemma band29_1056 : Band 28 1056 2150 := by
  refine ⟨0.32593,0.10425,5566,46.3,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max29 (hn : X.card = 29)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 2150 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 1056) (Q := 2150)
    (by rw [hn]; exact band29_1056) (by omega)
  omega

lemma band30_1170 : Band 29 1170 2323 := by
  refine ⟨0.27251,0.1,6348,50.68,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max30 (hn : X.card = 30)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 2323 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 1170) (Q := 2323)
    (by rw [hn]; exact band30_1170) (by omega)
  omega

lemma band31_1289 : Band 30 1289 1895 := by
  refine ⟨0.05506,0.09607,7200,71.7,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma band31_1895 : Band 30 1895 2501 := by
  refine ⟨0.2318,0.09607,7200,55.2,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max31 (hn : X.card = 31)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 2501 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 1895) (Q := 2501)
    (by rw [hn]; exact band31_1895) (by omega)
  have z1 := band_reduce (by omega) hi hx hu hf hc hm (L := 1289) (Q := 1895)
    (by rw [hn]; exact band31_1289) (by omega)
  omega

end Four
end Furedi.Small
