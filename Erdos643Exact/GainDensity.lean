module

public import Erdos643Exact.TripleLimit

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Sufficient endpoint tests for a density bound with a prescribed slope. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {a b c d g e H u : ℝ}

def InverseTest (k : ℕ) (u H z a g : ℝ) : Prop :=
  0 ≤ g ∧ (a = 1 ∨ (0 < a ∧ a < 1 ∧ 0 < g ∧ z ≤ u-H*price k a ∧
    1-a ≤ g*(u-H*price k 1-z)))

lemma density_test (hk : 5 ≤ k) (hn : 2*k+2 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (ht : TraceGain X F k u H) (hs : U ⊆ X) (hU : U.card ≤ k-1)
    (ha : Dense X k F U a) (hH : 0 ≤ H)
    (he : pointSum (surplus X.card k F) U ≤ z+e) (he' : 0 ≤ e)
    (hb : ((k-1-U.card:ℕ):ℝ) ≤ d*((X.card-U.card:ℕ):ℝ))
    (h : InverseTest k u H z b g) :
    a ≤ b+g*d+g*e := by
  have h' : (∑ i ∈ X \ U, surplus X.card k F i) ≤ 1 := by
    refine le_trans ?_ (surplus_sum hk (by omega) hu hc)
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ hx _ =>
      surplus_nonneg hk (by omega) (erasure_upper hn hi) hu hf hc hx
  rw [add_right_comm]
  apply gain_average hk hn hu hf hc hi ht hs hU ha h.1 he
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) h').trans hb)
  intro t y hy ht'
  rw [add_assoc] at ht'
  rw [add_assoc,← mul_add]
  rcases h with ⟨hg,h|⟨h₁,h₂,h₃,h₄,h₅⟩⟩
  · rw [h]
    exact ht'.1.trans (le_add_of_nonneg_right (by positivity))
  exact gain_cap (by omega) hH h₁ h₂ (by positivity) h₃ h₄ h₅ ht'

lemma density_triple (hk : 5 ≤ k) (hn : 2*k+2 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (ht : TraceGain X F k u H) (hH : 0 ≤ H)
    (hl : ∀ i ∈ X, surplus X.card k F i ≤ z)
    (hb : ((k-1-3:ℕ):ℝ) ≤ d*((X.card-3:ℕ):ℝ))
    (h : InverseTest k u H z b g) (he : b+g*d ≤ c) :
    TripleLimit X F k (surplus X.card k F) c g := by
  intro w hw y hy i hii ne iw iy a ha
  let U : Finset V := {i,w,y}
  have p {j : V} (hj : j ∈ X) := surplus_nonneg hk (by omega) (erasure_upper hn hi) hu hf hc hj
  have s : U ⊆ X := insert_subset hii (insert_subset hw (singleton_subset_iff.mpr hy))
  have e : U.card = 3 := by simp [U,ne,iw,iy]
  apply le_trans _ (add_le_add_left he _)
  apply density_test hk hn hu hf hc hi ht s (by omega) ha hH _
    (add_nonneg (p hw) (p hy)) (by rw [e]; exact hb) h
  simp only [pointSum,U,Finset.sum_insert (by simp [iw,iy] : i ∉ ({w,y}:Finset V)),
    sum_pair ne]
  exact add_le_add (hl i hii) le_rfl

end Furedi.Small
