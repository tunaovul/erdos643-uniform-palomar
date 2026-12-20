module

public import Erdos643Exact.GainQuad

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A low-degree contradiction from two density bounds in rank six. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {u l c b₀ L g I : ℝ}

lemma moment6 (hn : 74 ≤ X.card)
    (hu : F ⊆ X.powersetCard 6) (hf : Admissible F) (hc : F.card = bound X.card 6)
    (hi : ∀ Z ⊆ X, 13 ≤ Z.card → Z.card < X.card → Upper Z 6)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (6-2))
    (hr : RootTest (6-2) a 1.6 u l c b₀ L) (hg : 0 ≤ g) (hl₀ : 0 ≤ l)
    (hp : TripleLimit X F 6 (surplus X.card 6 F) (u/4) g)
    (hp' : QuadLimit X F (l*s))
    (h₂ : I*(X.card:ℝ)^2*s ≤ ∑ w ∈ X, ∑ y ∈ X, ((col X 6 F w y).card:ℝ))
    (hi' : 2.4*(4*g) < (c*I-L-3.465)*X.card)
    (e : 50*l ≤ a)
    (e' : 2*((6-1:ℕ):ℝ)^4*((X.card-3).choose (6-5):ℝ) ≤ a*s) : False := by
  let f := surplus X.card 6 F
  have fp : ∀ i ∈ X, 0 ≤ f i := fun _ hx => surplus_nonneg (by decide : 5 ≤ 6) (by omega)
    (erasure_upper (by omega) hi) hu hf hc hx
  have fs : (∑ i ∈ X, f i) ≤ 1 := surplus_sum (by decide : 5 ≤ 6) (by omega) hu hc
  have h : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X 6 F w y) i ≤ u*s+extra (4*g) s f w y := by
    intro w hw y hy i hii
    have h := hp.col_limit (by decide) (by omega) (div_nonneg hr.pu (by norm_num))
      hg fp hs he hw hy hii
    norm_num only [show 6-2=4 by decide,Nat.cast_ofNat] at h
    unfold extra f
    linarith only [h]
  have h' : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, ∀ j ∈ X, j ≠ i →
      degree ((col X 6 F w y).filter (i ∈ ·)) j ≤ l*s := by
    intro w hw y hy i hii j hj ne
    exact hp'.pair_limit (by positivity) hw hy hii hj ne
  have h₁ := mass_root hr (by positivity) hl₀ fp fs h h' hs h₂ (by omega) hi'
  have hv := validRoot hr (by positivity) fp h hs
  have h₃ : 2*((6-1:ℕ):ℝ)^2*(⌊l*s⌋₊:ℝ) ≤ a*s := by
    norm_num only [show 6-1=5 by decide,Nat.cast_ofNat]
    linarith only [Nat.floor_le (by positivity : 0 ≤ l*s),mul_le_mul_of_nonneg_right e hs.le]
  have h₄ := sharp_upper (by decide) hf hv (by norm_num : (0:ℝ) ≤ 2.5)
    (joint_of_scale_lim (by decide) hf hv h₃ e' (hp'.common_limit hu) le_rfl)
  rw [← he] at h₄
  have hn' : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  linarith only [h₄,pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0),
    show 0 < (X.card:ℝ)^4*s^2 by positivity]

end Weighted
end Furedi.Small
