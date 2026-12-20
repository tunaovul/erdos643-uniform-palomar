module

public import Erdos643Exact.Near

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lemma 9. The induction hypothesis on each vertex deletion gives a lower
bound S−B for every degree. Using this common lower bound avoids a floor case split. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {k n : ℕ} {x : V}

def MaxDegree (F : Finset (Finset V)) (X : Finset V) (x : V) :=
  ∀ i ∈ X, degree F i ≤ degree F x

def blocks (n k : ℕ) : ℝ := ((n-1)/k : ℕ)

lemma blocks_nonneg (n k : ℕ) : 0 ≤ blocks n k := Nat.cast_nonneg _

lemma blocks_mul (hn : 1 ≤ n) : (k : ℝ) * blocks n k ≤ (n : ℝ)-1 := by
  have h := Nat.mul_div_le (n-1) k
  rw [blocks, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn]
  exact_mod_cast h

lemma degree_lower (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hx : x ∈ X) : S X.card k - B X.card k ≤ degree F x := by
  have h := hi x hx (outside F x) (outside_sub hu) (hf.mono (filter_subset _ _))
  rw [card_erase_of_mem hx, bound, show X.card-1-1 = X.card-2 by omega] at h
  have h' := h.trans (Nat.add_le_add_left (Nat.div_le_div_right (show X.card-2 ≤ X.card-1 by omega)) _)
  have h'' : ((outside F x).card : ℝ) ≤ B X.card k + blocks X.card k := by
    unfold B blocks
    exact_mod_cast h'
  have he := degree_outside F x
  rw [hc, ← M, M_eq, ← blocks] at he
  linarith

lemma degree_upper (hk : 1 ≤ k) (hu : F ⊆ X.powersetCard k) (hx : x ∈ X) :
    degree F x ≤ S X.card k := by
  unfold degree S
  rw [← card_star hx hk]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))

lemma total_excess (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    (k : ℝ) * M n k - n * (S n k - B n k) = B n k + k * blocks n k := by
  rw [M_eq, ← blocks]
  linarith only [B_mul hk hn]

lemma offset_sum (hn : 0 < X.card) (hu : F ⊆ X.powersetCard k) :
    ∑ i ∈ X, offset X k F i = 0 := by
  unfold offset
  rw [sum_sub_distrib, degree_sum hu, sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_self]

lemma max_variance (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X) (hmax : MaxDegree F X x) :
    Lambda X.card k - delta X k F ≤ offset X k F x + k * blocks X.card k := by
  let d := S X.card k - B X.card k
  let a := (k : ℝ) * F.card / X.card
  have hm : (F.card : ℝ) = M X.card k := by rw [hc, M]
  have hn' : k+1 ≤ X.card := by omega
  have hn₀ : (0 : ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hb := B_pos hn'
  have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (blocks_nonneg X.card k)
  have ht := total_excess (show 1 ≤ k by omega) hn'
  have hda : d ≤ a := by
    unfold a
    rw [le_div_iff₀ hn₀, hm]
    unfold d
    linarith only [ht,hb,hr]
  have hox : offset X k F x ≤ B X.card k := by
    change degree F x - a ≤ _
    unfold d at hda
    linarith only [degree_upper (by omega) hu hx,hda]
  have h : (∑ i ∈ X, ((offset X k F i)^2 + (a-d)*offset X k F i)) ≤
      ∑ i ∈ X, offset X k F x * (degree F i - d) := by
    apply sum_le_sum
    intro i hi'
    have h1 : offset X k F i ≤ offset X k F x := sub_le_sub (hmax i hi') le_rfl
    have h2 : 0 ≤ degree F i - d := sub_nonneg.mpr (degree_lower hi hu hf hc hi')
    have he : degree F i - d = offset X k F i + (a-d) := by
      unfold offset a
      ring
    linarith only [mul_le_mul_of_nonneg_right h1 h2, congrArg (fun z : ℝ => offset X k F i * z) he]
  rw [sum_add_distrib, ← mul_sum, offset_sum (by omega) hu, mul_zero, add_zero, ← mul_sum,
    sum_sub_distrib, degree_sum hu, sum_const, nsmul_eq_mul, variance (by omega) hn' hu, hm] at h
  unfold d at h
  rw [ht] at h
  unfold Lambda
  apply le_of_mul_le_mul_left _ hb
  linarith only [h, mul_le_mul_of_nonneg_right hox hr]

lemma E_add_blocks (hk : 3 ≤ k) (hn : 2*k+1 ≤ n) :
    E n k + blocks n k ≤ 2 * (n.choose (2*k) : ℝ) / G n k := by
  have hs := S_pos (show k ≤ n by omega)
  have hg := G_pos hk hn
  have hd := D_pos (show 2*k ≤ n by omega)
  have hr := blocks_nonneg n k
  have h : G n k * S n k ≤ D n k * M n k := by
    rw [M_eq, ← blocks]
    exact mul_le_mul (G_le_D ..) (le_add_of_nonneg_right hr) hs.le hd.le
  rw [E, ← blocks]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hr]

lemma Lambda_bound (hk : 1 ≤ k) (hn : k ≤ n) (hm : M n k ≤ N n k) :
    M n k - k * M n k / n ≤ Lambda n k + blocks n k := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp := N_pos hn
  have e : (k : ℝ) * M n k / n = S n k * M n k / N n k := by
    field_simp
    linarith only [congrArg (fun a : ℝ => a * M n k) (S_mul hk hn)]
  rw [e, Lambda]
  field_simp
  have hm' : M n k = S n k + blocks n k := M_eq n k
  linarith only [mul_le_mul_of_nonneg_right hm (blocks_nonneg n k),
    congrArg (fun t : ℝ => t * M n k) hm']

/-- Lemma 9, using the spectral estimate and the inductive bound on erasures. -/
theorem max_outside (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X) (hmax : MaxDegree F X x) :
    ((outside F x).card : ℝ) ≤ 2 * (X.card.choose (2*k) : ℝ) / G X.card k + (X.card - (1:ℝ)) := by
  have hm : (F.card : ℝ) = M X.card k := by rw [hc, M]
  have hmn : M X.card k ≤ N X.card k := by
    rw [← hm, N, ← card_powersetCard]
    exact Nat.cast_le.mpr (card_le_card hu)
  have h := max_variance hk hn hi hu hf hc hx hmax
  rw [offset, hm] at h
  have hq := degree_outside F x
  rw [hm] at hq
  linarith only [h,hq, Lambda_bound (by omega) (by omega) hmn, delta_le_E hk hn hu hf hc,
    E_add_blocks hk hn, blocks_mul (k := k) (show 1 ≤ X.card by omega)]

end Furedi.Spectral
