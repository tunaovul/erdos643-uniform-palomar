module

public import Erdos643Exact.Boost

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Proposition 15 via the weighted column argument and trace averaging. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B T D W : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {x : V} {a : ℝ}

lemma dense_point (hk : 1 ≤ k) (hx : x ∈ X) :
    Dense X k F {x} a ↔ a * S X.card k ≤ degree F x := by
  have e : through F {x} = F.filter (x ∈ ·) := by ext; simp
  rw [Dense,through_singleton,card_star hx hk,e]
  rfl

theorem far_point (hk : 32 ≤ k) (hn : farLimit k ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    ∃ x ∈ X, 20*(k:ℝ)*(outside F x).card ≤ 33*S X.card k := by
  obtain ⟨D,sd,cd,hd⟩ := dense_triple hk hn hu hf hc
  have g := boost_first hk hn hu hf hc hi sd (by omega) hd
  obtain ⟨x,hx,hm⟩ := D.exists_max_image (degree F) (card_pos.mp (by omega))
  have h := sum_le_card_nsmul D _ _ hm
  rw [cd,nsmul_eq_mul] at h
  have hv := Local.cube_space hk (Local.far_space hk hn).2
  have h₁ : Dense X k F {x} (1/4) := by
    rw [dense_point (by omega) (sd hx)]
    unfold pointSum at g
    norm_num at h
    linarith only [h,g,S_pos (show k ≤ X.card by omega)]
  have sx := singleton_subset_iff.mpr (sd hx)
  have cx : ({x} : Finset V).card ≤ k-1 := by simp; omega
  have h₂ : Dense X k F {x} (4/5) := by
    rw [dense_point (by omega) (sd hx)]
    simpa [pointSum] using boost_first hk hn hu hf hc hi sx cx h₁
  have h₃ := boost hk hn hu hf hc hi sx cx h₂ (by norm_num) (by norm_num)
    (b := 3/2) (by norm_num) (by norm_num)
  rw [pointSum,sum_singleton] at h₃
  refine ⟨x,sd hx,?_⟩
  linarith only [h₃,congrArg (fun t : ℝ => k*t) (degree_outside F x)]

end Furedi.Columns
