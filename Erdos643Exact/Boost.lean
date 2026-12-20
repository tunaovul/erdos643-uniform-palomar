module

public import Erdos643Exact.TraceLoss

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! From density on a small prescribed set to concentration of the degrees. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B T D W : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V} {a : ℝ}

lemma mixed_loss {b : ℝ} {w m n : ℕ} (hk : 32 ≤ k) (hn : 1000*k ≤ n)
    (hb : 0 ≤ b) (hab : 1 ≤ b*(a-1/20-1/1000))
    (hw : (a-1/20)*n ≤ (w:ℝ)) (hm : (w-k)*m ≤ n.choose k) :
    (k:ℝ)*m ≤ b*S n k := by
  have h : (n:ℝ) ≤ b*((w-k:ℕ):ℝ) := by
    have h₀ : (1000:ℝ)*k ≤ n := by exact_mod_cast hn
    have h₁ : (w:ℝ) ≤ ((w-k:ℕ):ℝ)+k := by exact_mod_cast (show w ≤ (w-k)+k by omega)
    have g : (a-1/20-1/1000)*n ≤ ((w-k:ℕ):ℝ) := by linarith
    linarith only [mul_le_mul_of_nonneg_left g hb,
      mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (α := ℝ) n)]
  have h' : ((w-k:ℕ):ℝ)*m ≤ N n k := by unfold N; exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast (show 0 < n by omega))
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (k:ℝ)*m by positivity),
    mul_le_mul_of_nonneg_left h' (show 0 ≤ b*(k:ℝ) by positivity),
    congrArg (fun t : ℝ => b*t) (S_mul (show 1 ≤ k by omega) (show k ≤ n by omega))]

theorem boost (hk : 32 ≤ k) (hn : farLimit k ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hd : D ⊆ X) (hd' : D.card ≤ k-1) (ha : Dense X k F D a) (ha₁ : a ≤ 1) (ha₀ : 1/4 ≤ a)
    {b : ℝ} (hb : 0 ≤ b) (hab : 1 ≤ b*(a-1/20-1/1000)) :
    (k:ℝ)*F.card ≤ k*pointSum (degree F) D + (b+3/20)*S X.card k := by
  obtain ⟨T,ht,hw,he⟩ := select_trace hk hn hu hc hd hd' ha ha₁ ha₀
  obtain ⟨ht,dt⟩ := mem_through.mp ht
  obtain ⟨m,hm,h⟩ := trace_loss (by omega) hu hf ht hi
  have hn' : 1000*k ≤ X.card := (Local.cube_space hk (Local.far_space hk hn).2).trans
    (Nat.sub_le ..)
  have h₁ := mixed_loss hk hn' hb hab hw hm
  have h₂ := pure_loss hk hn' (w := (through F T).card) (by
    linarith only [hw,mul_le_mul_of_nonneg_right ha₀ (Nat.cast_nonneg (α := ℝ) X.card)])
  have e : pointSum (degree F) (T \ D) + pointSum (degree F) D = pointSum (degree F) T :=
    sum_sdiff dt
  rw [← e] at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k),h₁,h₂,he]

lemma boost_first (hk : 32 ≤ k) (hn : farLimit k ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hd : D ⊆ X) (hd' : D.card ≤ k-1) (ha : Dense X k F D (1/4)) :
    4/5 * S X.card k ≤ pointSum (degree F) D := by
  have g := boost hk hn hu hf hc hi hd hd' ha (by norm_num) le_rfl
    (b := 6) (by norm_num) (by norm_num)
  have h : S X.card k ≤ F.card := by
    rw [hc,bound,Nat.cast_add,S]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₀ : (32:ℝ) ≤ k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by linarith)
  have hv := Local.cube_space hk (Local.far_space hk hn).2
  linarith only [g,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right h₀ (S_pos (show k ≤ X.card by omega)).le,
    S_pos (show k ≤ X.card by omega)]

end Furedi.Columns
