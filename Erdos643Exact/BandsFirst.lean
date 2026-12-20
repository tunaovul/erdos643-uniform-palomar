module

public import Erdos643Exact.BlendRange

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Restrictions on the maximum degree for n=24..27. -/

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
lemma band24_486 : Band 23 486 933 := by
  refine ⟨0.06049,0.13245,2601,44.54,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma band24_933 : Band 23 933 1381 := by
  refine ⟨0.5,0.13245,2601,26.17,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max24 (hn : X.card = 24)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 1381 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 933) (Q := 1381)
    (by rw [hn]; exact band24_933) (by omega)
  have z1 := band_reduce (by omega) hi hx hu hf hc hm (L := 486) (Q := 933)
    (by rw [hn]; exact band24_486) (by omega)
  omega

lemma band25_616 : Band 24 616 1532 := by
  refine ⟨0.5,0.12565,3078,29.69,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max25 (hn : X.card = 25)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 1532 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 616) (Q := 1532)
    (by rw [hn]; exact band25_616) (by omega)
  omega

lemma band26_696 : Band 25 696 1187 := by
  refine ⟨0.06343,0.11952,3610,51.49,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma band26_1187 : Band 25 1187 1678 := by
  refine ⟨0.5,0.11952,3610,33.65,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max26 (hn : X.card = 26)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 1678 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 1187) (Q := 1678)
    (by rw [hn]; exact band26_1187) (by omega)
  have z1 := band_reduce (by omega) hi hx hu hf hc hm (L := 696) (Q := 1187)
    (by rw [hn]; exact band26_696) (by omega)
  omega

lemma band27_780 : Band 26 780 1300 := by
  refine ⟨0.05973,0.11396,4200,55.57,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma band27_1300 : Band 26 1300 1820 := by
  refine ⟨0.5,0.11396,4200,37.96,?_⟩
  constructor <;> norm_num [first,second,value,bend,blendGap,drift,rate,blendAt,rest,
    rise,capPoint,cost,Rect.mass,N,Spectral.B,bound,Nat.choose_eq_factorial_div_factorial]

lemma max27 (hn : X.card = 27)
    (hi : ∀ i ∈ X, Upper (X.erase i) 4) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4) (hm : MaxDegree F X x)
    (hi' : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : (outside F x).card > 1820 := by
  have hh : 24 ≤ X.card := by omega
  have e := missing_lower hh (by omega) hx hu hf hc hi' h
  have f := outside_eq (by decide) hx hu hc
  rw [hn] at e f
  norm_num [nearMin] at e f
  by_contra! g
  have z0 := band_reduce (by omega) hi hx hu hf hc hm (L := 1300) (Q := 1820)
    (by rw [hn]; exact band27_1300) (by omega)
  have z1 := band_reduce (by omega) hi hx hu hf hc hm (L := 780) (Q := 1300)
    (by rw [hn]; exact band27_780) (by omega)
  omega

end Four
end Furedi.Small
