module

public import Erdos643Exact.ExceptionalDegree

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The exceptional set must be empty at sufficiently high degree. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {v u p m d w : ℕ}

lemma half_choose (hk : 9 ≤ k) (hv : 0 < v) (hu : 2*u ≤ v) :
    8 * k * u.choose (k-1) * v ≤ u * v.choose (k-1) := by
  have half : (u:ℝ)/v ≤ 1/2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hv) (by norm_num)]
    exact_mod_cast (show u*2 ≤ 1*v by omega)
  have decay : 8*(k:ℝ)*(1/2:ℝ)^(k-2) ≤ 1 := by
    clear hu hv half
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show k+1-2=k-2+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
      have e : (9:ℝ) ≤ k := by exact_mod_cast hk
      linarith only [ih,mul_le_mul_of_nonneg_right e
        (show (0:ℝ) ≤ (1/2:ℝ)^(k-2) by positivity), show (0:ℝ) ≤ (1/2:ℝ)^(k-2) by positivity]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) half (k-2))
    (show 0 ≤ 8*(k:ℝ) by positivity)
  have h := fraction_choose (p := k-1) (show u ≤ v by omega) hv
  have g : 8*(k:ℝ)*(u.choose (k-1):ℝ) ≤ ((u:ℝ)/v)*v.choose (k-1) := by
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    rw [show k-1=k-2+1 by omega,pow_succ]
    have r := mul_le_mul_of_nonneg_right (e.trans decay)
      (show 0 ≤ (u:ℝ)/v * v.choose (k-2+1) by positivity)
    linarith only [r]
  rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr hv)] at g
  exact_mod_cast g

lemma empty_arith (hk : 10 ≤ k) (hp : p = k-1) (hv : 20*k ≤ v)
    (hw : 2*p*v.choose p ≤ 3*v*w)
    (hm : 6*m ≤ v.choose p ∨ (5*m ≤ v.choose p ∧ 4*p*v.choose p ≤ 5*v*w)) (h₁ : u*w ≤ 2*(p*m))
    (h₂ : u*w ≤ 2*(d + 2*u.choose p*k)) (hd : (v-u-p)*d ≤ u*v.choose p) :
    u = 0 := by
  have vs := Nat.choose_pos (show p ≤ v by omega)
  have h₃ : 2*p*(u*v.choose p) ≤ 3*v*(u*w) := by
    linarith only [Nat.mul_le_mul_left u hw]
  have he : 2*u ≤ v := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p*v.choose p by exact Nat.mul_pos (by omega) vs)
    rcases hm with hm|⟨hm,hw'⟩
    · linarith only [h₃,Nat.mul_le_mul_left (3*v) h₁,Nat.mul_le_mul_left (p*v) hm]
    · linarith only [Nat.mul_le_mul_left u hw',Nat.mul_le_mul_left (5*v) h₁,
        Nat.mul_le_mul_left (p*v) hm]
  have g : 2*v ≤ 5*(v-u-p) := by omega
  have h₄ : 2*v*d ≤ 5*(u*v.choose p) := by
    linarith only [Nat.mul_le_mul_right d g,hd]
  have h₅ := half_choose (by omega : 9 ≤ k) (show 0 < v by omega) he
  rw [← hp] at h₅
  have h₆ : 18*(u*v.choose p) ≤ 3*v*(u*w) :=
    (Nat.mul_le_mul_right _ (show 18 ≤ 2*p by omega)).trans h₃
  by_contra! hu
  have h₇ := Nat.mul_pos (Nat.pos_of_ne_zero hu) vs
  linarith only [h₆,h₄,h₅,h₇,Nat.mul_le_mul_left (3*v) h₂]

lemma high_empty (hk : 10 ≤ k) (hn : longEnd k < X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hm : 6*(missing X k F x).card ≤ (X.card-1).choose (k-1) ∨
      (5*(missing X k F x).card ≤ (X.card-1).choose (k-1) ∧ 5*k^2 ≤ X.card-2)) :
    exceptional X k F x = ∅ := by
  unfold longEnd at hn
  have h₁ := Nat.mul_le_mul_left k hk
  have h₂ : 3*k*(k-2) ≤ 3*k^2 := by
    rw [pow_two,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  rw [← pow_two] at h₁
  have hv : 20*k ≤ X.card-1 := by omega
  have sw := single_weight (a := 3) (by omega : 3 ≤ k) (by omega : 2*k ≤ X.card-1) (by omega)
  have wi := incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ X.card-1 by omega)
  rw [show k-1-1=k-2 by omega] at wi
  rw [Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at sw
  norm_num at sw
  have hw : 2*(k-1)*(X.card-1).choose (k-1) ≤
      3*(X.card-1)*weight (X.card-2*k) (k-1) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [wi,mul_le_mul_of_nonneg_left sw (Nat.cast_nonneg (α := ℝ) (X.card-1))]
  obtain ⟨g,h⟩ := exceptional_sums (by omega) (by omega) hx hu hf hc hi
  have md := mixed_bound (by omega) (by omega) hx hu hf
  have e : (regular X k F x).card = X.card-1-(exceptional X k F x).card := by
    rw [regular,card_sdiff_of_subset exceptional_sub,card_erase_of_mem hx]
  rw [e] at md
  apply card_eq_zero.mp
  refine empty_arith hk rfl hv hw ?_ g h md
  rcases hm with hm|⟨hm,hl⟩
  · exact Or.inl hm
  refine Or.inr ⟨hm,?_⟩
  have hs : 5*k*(k-2) ≤ X.card-1-1 :=
    (Nat.mul_le_mul_left (5*k) (Nat.sub_le k 2)).trans (by rw [mul_assoc,← pow_two]; omega)
  have sw' := single_weight (by omega : 3 ≤ k) (by omega : 2*k ≤ X.card-1) hs
  rw [Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at sw'
  norm_num at sw'
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [wi,mul_le_mul_of_nonneg_left sw' (Nat.cast_nonneg (α := ℝ) (X.card-1))]

theorem high_centre (hk : 10 ≤ k) (ht : k < 32) (hn : longEnd k < X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hm : 6*((outside F x).card:ℝ) ≤ S X.card k) :
    (missing X k F x).card ≤ 1 := by
  have h : 3*k+2 ≤ X.card := by
    unfold longEnd at hn
    have g := Nat.mul_le_mul_left k hk
    rw [← pow_two] at g
    omega
  have h' : 6*(outside F x).card ≤ (X.card-1).choose (k-1) := by
    unfold S at hm
    exact_mod_cast hm
  rw [outside_eq (by omega) hx hu hc,Nat.mul_add] at h'
  exact local_long hk ht h hx hu hf hc (high_empty hk hn hx hu hf hc hi (by omega)) (by omega)

end Furedi.Small
