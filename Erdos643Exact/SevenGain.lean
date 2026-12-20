module

public import Erdos643Exact.SevenChord

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A lower bound for the total excess on any trace with many extensions. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {m w : ℕ}

variable {u v b : ℝ}

lemma mixed7 (hn : 251 ≤ n) (hv : 7 ≤ v*n) (hv' : v ≤ 0.028)
    (hw : 0.25 ≤ (w:ℝ)/n) (hm : (w-7)*m ≤ n.choose 7) :
    (m:ℝ) ≤ ((1/7) / ((w:ℝ)/n-v))*S n 7 := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs := S_pos (show 7 ≤ n by omega)
  have h₁ : (w:ℝ) ≤ ((w-7:ℕ):ℝ)+7 := by exact_mod_cast (show w ≤ w-7+7 by omega)
  have h₃ : ((w:ℝ)/n-v)*n ≤ ((w-7:ℕ):ℝ) := by
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith only [h₁,hv]
  have h₄ : ((w-7:ℕ):ℝ)*m ≤ N n 7 := by unfold N; exact_mod_cast hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hw,hv'])]
  apply le_of_mul_le_mul_right _ hn'
  have e := S_mul (show 1 ≤ 7 by omega) (show 7 ≤ n by omega)
  rw [Nat.cast_ofNat] at e
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) m),h₄,e]

lemma pure7 (hn : 251 ≤ n) (hb : n ≤ b*((n:ℝ)-1))
    (hw : 0.25 ≤ (w:ℝ)/n) (hw' : w ≤ n) :
    ((n-w).choose 6:ℝ) ≤ (b-(w:ℝ)/n)^6*S n 7 := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hv : (0:ℝ) < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hw₀ : 1 ≤ w := by
    by_contra! h
    rw [show w=0 by omega] at hw
    norm_num at hw
  have le : ((n-w:ℕ):ℝ) / ((n-1:ℕ):ℝ) ≤ b-(w:ℝ)/n := by
    rw [div_le_iff₀ hv,Nat.cast_sub hw',Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    apply le_of_mul_le_mul_right _ hn'
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hb hn'.le,Nat.cast_nonneg (α := ℝ) w]
  apply (Local.fraction_choose (show n-w ≤ n-1 by omega) (show 0 < n-1 by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (by positivity) le _

lemma trace_surplus7 (hn : 251 ≤ n) (hv : 36 ≤ (1-u)*((n-1:ℕ):ℝ)) (he : T.card = 7-1) :
    pointSum (degree F) T ≤ (pointSum (surplus n 7 F) T + (1-u)) * S n 7 := by
  have hp := S_pos (show 7 ≤ n by omega)
  have hg : ((7-1:ℕ):ℝ) * (S n 7 - B n 7) ≤ (1-u) * S n 7 := by
    have h := Local.incidence_ratio (show 1 ≤ 6 by decide) (show 6 ≤ n-1 by omega)
    rw [show n-1-1=n-2 by omega] at h
    rw [S_sub_B (by decide) (by omega)]
    norm_num only [show 7-1=6 by decide,show 7-2=5 by decide,show 6-1=5 by decide,
      Nat.cast_ofNat] at h ⊢
    unfold S at *
    norm_num only [show 7-1=6 by decide] at *
    linarith only [congrArg (fun z : ℝ => (1-u)*z) h,mul_le_mul_of_nonneg_right hv
      (Nat.cast_nonneg (α := ℝ) ((n-2).choose 5)),hp]
  unfold pointSum surplus
  rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,he,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hg]

lemma gain_trace7 (hn : 251 ≤ X.card)
    (hu' : 36 ≤ (1-u)*((X.card-1:ℕ):ℝ)) (hv : 7 ≤ v*X.card) (hv' : v ≤ 0.028)
    (hb : X.card ≤ b*((X.card:ℝ)-1))
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hT : T ∈ X.powersetCard (7-1)) (hw : 0.25 ≤ ((through F T).card:ℝ)/X.card) :
    gain7 u v b (((through F T).card:ℝ)/X.card) ≤ pointSum (surplus X.card 7 F) T := by
  obtain ⟨m,hm,he⟩ := trace_loss_one (by decide) hu hf hT hi
  have h₁ := mixed7 hn hv hv' hw hm
  have h₂ := pure7 hn hb hw (through_trace hu hT (by decide))
  have h₃ := trace_surplus7 (F := F) hn hu' (mem_powersetCard.mp hT).2
  have h₄ : S X.card 7 ≤ F.card := by
    rw [hc,bound,Nat.cast_add,S]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (S_pos (show 7 ≤ X.card by omega))
  unfold gain7
  linarith only [he,h₁,h₂,h₃,h₄]

end Furedi.Small


