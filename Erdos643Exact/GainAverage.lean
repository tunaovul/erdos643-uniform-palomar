module

public import Erdos643Exact.TraceBudget

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Passing a linear bound on the extension density to a prescribed subset. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {d u g b c a : ℝ}

def TraceGain (X : Finset V) (F : Finset (Finset V)) (k : ℕ) (u b : ℝ) :=
  ∀ T ∈ X.powersetCard (k-1), ∀ z, pointSum (surplus X.card k F) T ≤ z →
    Gain k u b (((through F T).card:ℝ) / ((X.card-(k-1):ℕ):ℝ)) z

lemma trace_gain (hk : 4 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hb : ((X.card-(k-1)).choose (k-1):ℝ) ≤ b*S X.card k)
    (hw : ((k-1:ℕ):ℝ)^2 ≤ (1-u)*((X.card-1:ℕ):ℝ)) :
    TraceGain X F k u b := by
  intro T ht z he
  constructor
  · rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    apply Nat.cast_le.mpr
    rw [← ext_card (by omega) hu ht]
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2]
  intro h
  exact (gain_exact hk hn hu hf hc hi ht rfl h hb
    (sum_baseline (by omega) (by omega) hw (mem_powersetCard.mp ht).2)).trans he

lemma gain_average (hk : 5 ≤ k) (hn : 2*k+2 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (ht : TraceGain X F k u b) (hs : U ⊆ X) (hU : U.card ≤ k-1)
    (ha : Dense X k F U a) (hg : 0 ≤ g)
    (he : pointSum (surplus X.card k F) U ≤ z)
    (hb : ((k-1-U.card:ℕ):ℝ)*(∑ x ∈ X \ U, surplus X.card k F x) ≤ d*((X.card-U.card:ℕ):ℝ))
    (hz : ∀ t e, 0 ≤ e → Gain k u b t (z+e) → t ≤ c+g*e) :
    a ≤ c+g*d := by
  let f := surplus X.card k F
  let N : ℝ := ((X.card-(k-1):ℕ):ℝ)
  have fp : ∀ i ∈ X, 0 ≤ f i := fun _ hx => surplus_nonneg hk (by omega)
    (erasure_upper hn hi) hu hf hc hx
  have hp : 0 < N := Nat.cast_pos.mpr (by omega)
  have hq : (0:ℝ) < (traces X k U).card := by
    rw [traces,through,card_filter_powersetCard_subset _ _ _ hs hU]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ : (∑ T ∈ traces X k U, ((through F T).card:ℝ)) ≤
      ∑ T ∈ traces X k U, (c*N+(g*N)*pointSum f (T \ U)) := by
    apply sum_le_sum
    intro T hT
    obtain ⟨hT,hU⟩ := mem_through.mp hT
    have hg : 0 ≤ pointSum f (T \ U) :=
      sum_nonneg fun i h' => fp _ ((mem_powersetCard.mp hT).1 (mem_sdiff.mp h').1)
    have h₂ : pointSum f (T \ U) + pointSum f U = pointSum f T := sum_sdiff hU
    have h := hz _ _ hg (ht T hT _ (by unfold f at h₂ ⊢; linarith only [h₂,he]))
    rw [div_le_iff₀ hp] at h
    linarith only [h]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h₁
  have h₂ := trace_budget hs hU fp (by omega) hb
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  have h₃ : a*N*(traces X k U).card ≤ _ := average_dense hu (by omega) ha
  unfold f at *
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hg hp.le)]

end Furedi.Small
