module

public import Erdos643Exact.MassRoot

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-seven contradiction for a validated row of constants. -/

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

def pair7 (n : ℕ) : ℝ := if n ≤ 520 then uniform7 n else 1

lemma moment7 (hn : 251 ≤ X.card)
    (hu : F ⊆ X.powersetCard 7) (hf : Admissible F) (hc : F.card = bound X.card 7)
    (hi : ∀ Z ⊆ X, 15 ≤ Z.card → Z.card < X.card → Upper Z 7)
    (hl : ∀ j ∈ X, surplus X.card 7 F j ≤ limit7 X.card)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose (7-2))
    (hr : RootTest (7-2) a 1.6 u l c b₀ L) (hg : 0 ≤ g) (hl₀ : 0 ≤ l)
    (hp : ∀ d : ℝ, point7 X.card d * (5*s) ≤ u*s+g*s*d)
    (hp' : pair7 X.card*((X.card-2).choose (7-4):ℝ) ≤ l*s)
    (h₂ : I*(X.card:ℝ)^2*s ≤ ∑ w ∈ X, ∑ y ∈ X, ((col X 7 F w y).card:ℝ))
    (hi' : 2.4*g < (c*I-L-3.465)*X.card)
    (e : 2*((7-1:ℕ):ℝ)^2*((X.card-2).choose (7-4):ℝ) ≤ a*s)
    (e' : 2*((7-1:ℕ):ℝ)^4*((X.card-3).choose (7-5):ℝ) ≤ a*s) : False := by
  let f := surplus X.card 7 F
  have fp : ∀ i ∈ X, 0 ≤ f i := fun _ hx => surplus_nonneg (by decide : 5 ≤ 7) (by omega)
    (erasure_upper (by omega) hi) hu hf hc hx
  have fs : (∑ i ∈ X, f i) ≤ 1 := surplus_sum (by decide : 5 ≤ 7) (by omega) hu hc
  have h : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X 7 F w y) i ≤ u*s+extra g s f w y :=
    fun _ hw _ hy _ hii => (column_cap7 hn hu hf hc hi hl hs he hw hy hii).trans (hp _)
  have h' : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, ∀ j ∈ X, j ≠ i →
      degree ((col X 7 F w y).filter (i ∈ ·)) j ≤ l*s := by
    intro w hw y hy i hii j hj ne
    apply le_trans _ hp'
    unfold pair7
    split
    · exact pair_cap7 hn hu hf hc hi hl (by omega) hw hy hii hj ne
    rw [one_mul]
    exact col_codegree (by decide) hii hj ne
  have h₁ := mass_root hr hg hl₀ fp fs h h' hs h₂ (by omega) hi'
  have hv := validRoot hr hg fp h hs
  have h₄ := sharp_upper (by decide) hf hv (by norm_num : (0:ℝ) ≤ 2.5)
    (joint_of_scale (by decide) hf hv e e' le_rfl)
  rw [← he] at h₄
  have hn' : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  linarith only [h₄,pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0),
    show 0 < (X.card:ℝ)^4*s^2 by positivity]

end Weighted
end Furedi.Small
