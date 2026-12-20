module

public import Erdos643Exact.FiveGrid

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Score test with affine triple degrees in rank five. -/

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

variable {A B J P L c d m Z e u l g b₀ : ℝ}

variable {i₀ j₀ : ℕ} {I K R R' Y r z₀ x₀ y₀ H g₀ : ℝ}

lemma moment5 (hn : 52 ≤ i₀) (h₁ : i₀+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hc : F.card = bound X.card 5)
    (hi : ∀ Z ⊆ X, 11 ≤ Z.card → Z.card < X.card → Upper Z 5)
    (hs : 0 < s) (he : (X.card:ℝ)*s = X.card.choose 3)
    (hr : ScoreTest 3 a t J u l c b₀ m B L r) (hg : 0 ≤ g)
    (hp : TripleLimit X F 5 (surplus X.card 5 F) A g)
    (hp' : QuadLimit X F (l*s)) (hA : 0 ≤ A)
    (h₂ : I*X.card*((X.card-1:ℕ):ℝ)*s ≤ ∑ w ∈ X, ∑ y ∈ X, ((col X 5 F w y).card:ℝ))
    (hK : ((X.card-3).choose 3:ℝ) ≤ K*((X.card-1:ℕ):ℝ)*s)
    (hj : FiveJoint a t l Y) (ha : 1 ≤ a)
    (pR : 0 < R) (hR : ((X.card-3).choose 2:ℝ) ≤ R*s)
    (hU : A*R ≤ u)
    (hm : 2*r*(R*g) < (c*I-L-K/J-J*Y)*i₀) : False := by
  let f := surplus X.card 5 F
  have fp : ∀ i ∈ X, 0 ≤ f i := fun _ hx => surplus_nonneg (by decide : 5 ≤ 5) (by omega)
    (erasure_upper (by omega) hi) hu hf hc hx
  have fs : (∑ i ∈ X, f i) ≤ 1 := surplus_sum (by decide : 5 ≤ 5) (by omega) hu hc
  have h : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, degree (col X 5 F w y) i ≤ u*s+extra (R*g) s f w y := by
    intro w hw y hy i hii
    have h := hp.exact_limit (by decide) (by omega) hA hg fp (mul_pos pR hs) hR hw hy hii
    unfold extra f
    linarith only [h,mul_le_mul_of_nonneg_right hU hs.le]
  have hl := hr.pl
  have h' : ∀ w ∈ X, ∀ y ∈ X, ∀ i ∈ X, ∀ j ∈ X, j ≠ i →
      degree ((col X 5 F w y).filter (i ∈ ·)) j ≤ l*s := by
    intro w hw y hy i hii j hj ne
    exact hp'.pair_limit (by positivity) hw hy hii hj ne
  refine score_bound (Y := Y) hr (by positivity) fp fs h h' hs (by omega) (by decide) hf he h₂ hK ?_ ?_
  · intro W hw y z ne
    apply joint_five hs hw hr.pa hu hf ne hp' hl hj
    exact (five_scale (by omega) he).2.trans (le_mul_of_one_le_left hs.le ha)
  have pr := hr.pr
  have e : 0 < c*I-L-K/J-J*Y := pos_of_mul_pos_left
    (lt_of_le_of_lt (by positivity) hm) (by positivity)
  exact hm.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) e.le)

end Weighted
end Furedi.Small
