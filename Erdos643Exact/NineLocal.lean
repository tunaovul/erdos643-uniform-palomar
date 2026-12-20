module

public import Erdos643Exact.NineNumbers

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Local control with the rank-nine parameters. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {v t a q C m d b₃ b₄ : ℕ}

lemma nine_baseline (g : NineTest t v a q C) (hd : d = v-16)
    (hw : 100*d^2 ≤ m)
    (e : 10*((b₃-1)*(6+t).choose t)*d^2 ≤ a*64*m)
    (f : 10*((b₄-1)*(5+t).choose t)*d^3 ≤ a*512*m) :
    max (16*b₃) (512*b₄) * d^2 ≤ C*m := by
  subst d
  have hv := g.space
  have hv' : 0 < v-16 := by omega
  have h₃ := Nat.choose_pos (show t ≤ 6+t by omega)
  have h₄ := Nat.choose_pos (show t ≤ 5+t by omega)
  rw [max_mul_of_nonneg _ _ (Nat.zero_le _),max_le_iff]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*(6+t).choose t by positivity)
    linarith only [Nat.mul_le_mul_right m g.third,e,
      Nat.mul_le_mul_left ((6+t).choose t) hw,Nat.mul_le_mul_right ((6+t).choose t*(v-16)^2)
        (show b₃ ≤ b₃-1+1 by omega)]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*(v-16)*(5+t).choose t by positivity)
    linarith only [Nat.mul_le_mul_right m g.fourth,f,
      Nat.mul_le_mul_left ((v-16)*(5+t).choose t) hw,Nat.mul_le_mul_right ((5+t).choose t*(v-16)^3)
        (show b₄ ≤ b₄-1+1 by omega)]

lemma nine_geometric (hn : 29 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F)
    (hs : SmallInter (outside F x) h) (hh : h+t < 9) (ht : t ≤ 2)
    (g : NineTest t (X.card-1) a q C) {i : ℕ} (hi : 3 ≤ i) (hl : i ≤ 9) :
    10*scaledDegree (outside F x) 9 i t*(X.card-18+1)^(i-1) ≤
      a*8^(i-1)*(missing X 9 F x).card := by
  let d := ((X.card-18:ℕ):ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  have ha := g.grow
  rw [show X.card-1-16=X.card-18+1 by omega] at ha
  have hg : 20*d + ((6+t:ℕ):ℝ)*8*a ≤ a*d := by
    unfold d
    exact_mod_cast ha
  have e : 2 + ((9-3+t:ℕ):ℝ)*(8/d)*((a:ℝ)/10) ≤ a/10 := by
    field_simp
    linarith only [hg]
  have h₀ := scaled_geometric hn hx hu hf hs hh ht (by positivity) (by positivity)
    (le_of_eq (div_mul_cancel₀ 8 hd.ne').symm) e hi hl
  rw [div_pow] at h₀
  field_simp at h₀
  have h' : 10*(scaledDegree (outside F x) 9 i t:ℝ)*d^(i-1) ≤
      a*8^(i-1)*(missing X 9 F x).card := by linarith only [h₀]
  unfold d at h'
  exact_mod_cast h'

theorem nine_local (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (he : exceptional X 9 F x = ∅) (ht : t ≤ 2)
    (g : NineTest t v a q C) (hv : v ≤ X.card-1)
    (cut : ∀ h, 5 ≤ h → h < 9 → (∃ A ∈ outside F x, ∃ B ∈ outside F x,
        A ≠ B ∧ (A ∩ B).card = h) → weight (X.card-18) h ≤ (missing X 9 F x).card → h+t < 9) :
    (missing X 9 F x).card ≤ 1 := by
  have hv' := g.space
  have hn : 29 ≤ X.card := by omega
  by_contra! hm
  obtain ⟨A,ha,B,hb,ne,h'⟩ := small_half (by decide) (by decide) hn hx hu hf hc hm
  obtain ⟨h,hh,hl,hs,U,hU,W,hW,ne',he'⟩ := max_intersection (outside_sub hu)
    ⟨A,ha,B,hb,ne,le_rfl⟩
  have hw := weight_le_missing (by omega) hx hu hf hU hW ne' he' (by omega)
  have h₀ := cut h (by omega) hl ⟨U,hU,W,hW,ne',he'⟩ hw
  have h₁ := (weight5 (show 50 ≤ X.card-18+1 by omega)).trans
    ((weight_mono _ (show 5 ≤ h by omega)).trans hw)
  have g' := g.mono hv
  have g₃ := nine_geometric hn hx hu hf hs h₀ ht g' (by decide : 3 ≤ 3) (by decide)
  have g₄ := nine_geometric hn hx hu hf hs h₀ ht g' (by decide : 3 ≤ 4) (by decide)
  have hb := nine_baseline g' (by omega) h₁
    (b₃ := maxThrough (outside F x) 3) (b₄ := maxThrough (outside F x) 4) g₃ g₄
  obtain ⟨e,hg,he'⟩ := cover_incidence (by omega) (by omega) hx hu hf (le_max_left ..)
    (le_max_right ..) hc he
  exact nine_arith g' (by omega) hb he' hg (by omega)

end Furedi.Small
