module

public import Erdos643Exact.NineBase

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Eliminate exceptional points and apply the local result for all large sizes. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {v u w m d : ℕ}

lemma nine_empty_arith (hv : 200 ≤ v)
    (hw : 16*v.choose 8 ≤ 3*v*w)
    (hm : 6*m ≤ v.choose 8 ∨ (50*m ≤ 11*v.choose 8 ∧ 72*v.choose 8 ≤ 10*v*w))
    (h₁ : u*w ≤ 2*(8*m))
    (h₂ : u*w ≤ 2*(d + 2*u.choose 8*9)) (hd : (v-u-8)*d ≤ u*v.choose 8) :
    u = 0 := by
  have vs := Nat.choose_pos (show 8 ≤ v by omega)
  have h₃ : 16*(u*v.choose 8) ≤ 3*v*(u*w) := by
    linarith only [Nat.mul_le_mul_left u hw]
  have he : 2*u ≤ v := by
    apply Nat.le_of_mul_le_mul_right _ vs
    rcases hm with hm|⟨hm,hw'⟩
    · linarith only [h₃,Nat.mul_le_mul_left (3*v) h₁,Nat.mul_le_mul_left v hm]
    · linarith only [Nat.mul_le_mul_left u hw',Nat.mul_le_mul_left (10*v) h₁,
        Nat.mul_le_mul_left v hm,Nat.zero_le (v*v.choose 8)]
  have h₄ : 4*v*d ≤ 9*(u*v.choose 8) := by
    linarith only [Nat.mul_le_mul_right d (show 4*v ≤ 9*(v-u-8) by omega),hd]
  have h₅ := half_choose (by decide : 9 ≤ 9) (show 0 < v by omega) he
  by_contra! hu
  have h₇ := Nat.mul_pos (Nat.pos_of_ne_zero hu) vs
  change 8*9*u.choose 8*v ≤ u*v.choose 8 at h₅
  linarith only [h₃,h₄,h₅,h₇,Nat.mul_le_mul_left (3*v) h₂]

lemma nine_empty (hn : 201 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (hi : ∀ Z ⊆ X, 19 ≤ Z.card → Z.card < X.card → Upper Z 9)
    (hm : 6*(missing X 9 F x).card ≤ (X.card-1).choose 8 ∨
      (50*(missing X 9 F x).card ≤ 11*(X.card-1).choose 8 ∧ 1301 ≤ X.card)) :
    exceptional X 9 F x = ∅ := by
  have wi := incidence_ratio (show 1 ≤ 8 by decide) (show 8 ≤ X.card-1 by omega)
  norm_num only [Nat.cast_ofNat,show 8-1=7 by decide] at wi
  have sw (a : ℕ) (ha : a*9*(9-2) ≤ X.card-1-1) :
      (a-1)*8*(X.card-1).choose 8 ≤ a*(X.card-1)*weight (X.card-18) 8 := by
    have g := single_weight (by decide : 3 ≤ 9) (by omega : 2*9 ≤ X.card-1) ha
    rw [Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at g
    norm_num only [show 9-2=7 by decide,show 9-1=8 by decide,show 2*9=18 by decide] at g
    rcases a with _|a
    · simp
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.add_sub_cancel]
    push_cast at g ⊢
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (X.card-1)),
      congrArg (fun t : ℝ => a*t) wi]
  obtain ⟨g,h⟩ := exceptional_sums (by decide) (by omega) hx hu hf hc hi
  have md := mixed_bound (by decide) (by omega) hx hu hf
  rw [regular,card_sdiff_of_subset exceptional_sub,card_erase_of_mem hx] at md
  apply card_eq_zero.mp
  refine nine_empty_arith (by omega : 200 ≤ X.card-1) (sw 3 (by omega)) ?_ g h md
  exact hm.imp id fun h => ⟨h.1,sw 10 (by omega)⟩

lemma nine_finish (hn : 181 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (he : exceptional X 9 F x = ∅) : (missing X 9 F x).card ≤ 1 := by
  apply nine_local hx hu hf hc he (by decide : 1 ≤ 2) nine_long (by omega)
  intro h _ hh hp _
  by_contra! g
  have e : h = 9-1 := by omega
  subst h
  have hl : ∀ A ∈ outside F x, ∀ B ∈ outside F x, A ≠ B →
      (A ∩ B).card < 9-1 := by
    intro A ha B hb ne
    by_contra! hi
    have ca := (mem_powersetCard.mp (outside_sub hu ha)).2
    have cb := (mem_powersetCard.mp (outside_sub hu hb)).2
    have ce : (A ∩ B).card = 9-1 := by
      by_contra! hn'
      exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have hm : ∀ T ∈ heavy X 9 F x (9-1), False := by
      intro T ht'
      obtain ⟨st,ct⟩ := mem_powersetCard.mp (mem_filter.mp ht').1
      rw [show 9-(9-1)=1 by omega] at ct
      obtain ⟨i,rfl⟩ := card_eq_one.mp ct
      have e : i ∈ Local.exceptional X 9 F x := mem_filter.mpr ⟨st (mem_singleton_self i),ht'⟩
      simp [he] at e
    exact (heavy_diff (by omega) hx hu hf ha hb ne ce (by omega)).elim (hm _) (hm _)
  obtain ⟨A,ha,B,hb,ne,ce⟩ := hp
  exact (hl A ha B hb ne).ne ce

end Furedi.Small
