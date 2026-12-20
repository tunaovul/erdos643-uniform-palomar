module

public import Erdos643Exact.Surplus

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

lemma gain_mixed (hk : 10 ≤ k) (hn : 280*k ≤ n)
    (hw : 0.215 ≤ (w:ℝ)/n) (hm : (w-k)*m ≤ n.choose k) :
    (m:ℝ) ≤ (0.1 / ((w:ℝ)/n-0.004))*S n k := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs := S_pos (show k ≤ n by omega)
  have h₁ : (w:ℝ) ≤ ((w-k:ℕ):ℝ)+k := by exact_mod_cast (show w ≤ w-k+k by omega)
  have h₂ : 250*(k:ℝ) ≤ n := by exact_mod_cast (show 250*k ≤ n by omega)
  have h₃ : ((w:ℝ)/n-0.004)*n ≤ ((w-k:ℕ):ℝ) := by
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith only [h₁,h₂]
  have h₄ : ((w-k:ℕ):ℝ)*m ≤ N n k := by unfold N; exact_mod_cast hm
  have hp : (10:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hw])]
  apply le_of_mul_le_mul_right _ hn'
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) m),h₄,
    S_mul (show 1 ≤ k by omega) (show k ≤ n by omega),
    mul_le_mul_of_nonneg_right hp (N_pos (show k ≤ n by omega)).le]

lemma gain_pure (hk : 10 ≤ k) (hn : 280*k ≤ n)
    (hw : 0.215 ≤ (w:ℝ)/n) (hw' : w ≤ n) :
    ((n-w).choose (k-1):ℝ) ≤ (1.001-(w:ℝ)/n)^9*S n k := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hv : (0:ℝ) < ((n-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀ : 2800 ≤ (n:ℝ) := by exact_mod_cast (show 2800 ≤ n by omega)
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

lemma gain_trace (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hT : T ∈ X.powersetCard (k-1)) (hw : 0.215 ≤ ((through F T).card:ℝ)/X.card) :
    gain (((through F T).card:ℝ)/X.card) ≤ pointSum (surplus X.card k F) T := by
  obtain ⟨_,h,_⟩ := tail_space hk ht hn
  obtain ⟨m,hm,he⟩ := trace_loss (by omega) hu hf hT hi
  have h₁ := gain_mixed hk (by omega) hw hm
  have h₂ := gain_pure hk (by omega) hw (through_trace hu hT (by omega))
  have h₃ := surplus_trace (F := F) hk ht hn (mem_powersetCard.mp hT).2
  have h₄ : S X.card k ≤ F.card := by
    rw [hc,bound,Nat.cast_add,S]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (S_pos (show k ≤ X.card by omega))
  unfold gain
  linarith only [he,h₁,h₂,h₃,h₄]

end Furedi.Small
