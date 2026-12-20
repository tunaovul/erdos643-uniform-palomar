module

public import Erdos643Exact.NineChord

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

lemma mixed9 (hk : 9 ≤ k) (hn : 144*k ≤ n)
    (hw : 0.255 ≤ (w:ℝ)/n) (hm : (w-k)*m ≤ n.choose k) :
    (m:ℝ) ≤ ((1/9) / ((w:ℝ)/n-0.007))*S n k := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs := S_pos (show k ≤ n by omega)
  have h₁ : (w:ℝ) ≤ ((w-k:ℕ):ℝ)+k := by exact_mod_cast (show w ≤ w-k+k by omega)
  have h₂ : 1000*(k:ℝ) ≤ 7*n := by exact_mod_cast (show 1000*k ≤ 7*n by omega)
  have h₃ : ((w:ℝ)/n-0.007)*n ≤ ((w-k:ℕ):ℝ) := by
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith only [h₁,h₂]
  have h₄ : ((w-k:ℕ):ℝ)*m ≤ N n k := by unfold N; exact_mod_cast hm
  have hp : (9:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hw])]
  apply le_of_mul_le_mul_right _ hn'
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) m),h₄,
    S_mul (show 1 ≤ k by omega) (show k ≤ n by omega),
    mul_le_mul_of_nonneg_right hp (N_pos (show k ≤ n by omega)).le]

lemma pure9 (hk : 9 ≤ k) (hn : 140*k ≤ n)
    (hw : 0.255 ≤ (w:ℝ)/n) (hw' : w ≤ n) :
    ((n-w).choose (k-1):ℝ) ≤ (1.001-(w:ℝ)/n)^8*S n k := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hv : (0:ℝ) < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀ : 1260 ≤ (n:ℝ) := by exact_mod_cast (show 1260 ≤ n by omega)
  have hw₀ : 1 ≤ w := by
    by_contra! h
    rw [show w=0 by omega] at hw
    norm_num at hw
  have le : ((n-w:ℕ):ℝ) / ((n-1:ℕ):ℝ) ≤ 1.001-(w:ℝ)/n := by
    rw [div_le_iff₀ hv,Nat.cast_sub hw',Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    apply le_of_mul_le_mul_right _ hn'
    field_simp
    linarith only [hn₀,Nat.cast_nonneg (α := ℝ) w,
      mul_le_mul_of_nonneg_right hn₀ hn'.le]
  apply (Local.fraction_choose (show n-w ≤ n-1 by omega) (show 0 < n-1 by omega)).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) le _).trans
    (pow_le_pow_of_le_one (le_trans (by positivity) le) (by linarith) (by omega))

lemma trace_surplus9 (hn : 1301 ≤ n) (he : T.card = 9-1) :
    pointSum (degree F) T ≤ (pointSum (surplus n 9 F) T + 0.05) * S n 9 := by
  have hp := S_pos (show 9 ≤ n by omega)
  have hg : ((9-1:ℕ):ℝ) * (S n 9 - B n 9) ≤ 0.05 * S n 9 := by
    have h := Local.incidence_ratio (show 1 ≤ 8 by decide) (show 8 ≤ n-1 by omega)
    rw [show n-1-1=n-2 by omega] at h
    rw [S_sub_B (by decide) (by omega)]
    norm_num only [show 9-1=8 by decide,show 9-2=7 by decide,show 8-1=7 by decide,
      Nat.cast_ofNat] at h ⊢
    have hv : 1300 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 1300 ≤ n-1 by omega)
    unfold S at *
    norm_num only [show 9-1=8 by decide] at *
    linarith only [h,mul_le_mul_of_nonneg_right hv
      (Nat.cast_nonneg (α := ℝ) ((n-2).choose 7)),hp]
  unfold pointSum surplus
  rw [← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,he,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [hg]

lemma gain_trace9 (hn : 1301 ≤ X.card)
    (hu : F ⊆ X.powersetCard 9) (hf : Admissible F) (hc : F.card = bound X.card 9)
    (hi : ∀ Z ⊆ X, 19 ≤ Z.card → Z.card < X.card → Upper Z 9)
    (hT : T ∈ X.powersetCard (9-1)) (hw : 0.255 ≤ ((through F T).card:ℝ)/X.card) :
    gain9 (((through F T).card:ℝ)/X.card) ≤ pointSum (surplus X.card 9 F) T := by
  obtain ⟨m,hm,he⟩ := trace_loss (by decide) hu hf hT hi
  have h₁ := mixed9 (by decide) (by omega) hw hm
  have h₂ := pure9 (by decide : 9 ≤ 9) (by omega) hw (through_trace hu hT (by decide))
  have h₃ := trace_surplus9 (F := F) hn (mem_powersetCard.mp hT).2
  have h₄ : S X.card 9 ≤ F.card := by
    rw [hc,bound,Nat.cast_add,S]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (S_pos (show 9 ≤ X.card by omega))
  unfold gain9
  linarith only [he,h₁,h₂,h₃,h₄]

end Furedi.Small
