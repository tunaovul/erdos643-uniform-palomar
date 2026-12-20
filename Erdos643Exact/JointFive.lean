module

public import Erdos643Exact.CommonScore

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Joint estimate for rank five. -/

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

variable {Y : ℝ}

structure FiveJoint (a t l Y : ℝ) : Prop where
  one : 1 ≤ Y
  tri : 6 ≤ Y*t^2
  side : 24*l ≤ (Y-1)*(t*a)
  iso : 36*l*a+324*l^2*t ≤ Y*t*a^2
  three : (48*l)^2 ≤ Y*a^2

lemma joint_five (hs : 0 < s) (hv : Valid X 5 F W (a*s) t) (ha : 0 < a)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F) (hne : y ≠ z)
    (hl : QuadLimit X F (l*s)) (pl : 0 ≤ l)
    (h : FiveJoint a t l Y) (hb : 256 ≤ a*s) :
    ∑ w ∈ X, joint X 5 F W w y z ≤ Y := by
  have ht := hv.ht
  have dm : (⌊l*s⌋₊:ℝ) ≤ l*s := Nat.floor_le (by positivity)
  have hm : (0:ℝ) ≤ ⌊l*s⌋₊ := by positivity
  have lim := hl.common_limit hu y z
  refine common_score (by decide) hv hf hne lim
    (max_le h.one ((div_le_iff₀ (by positivity)).mpr h.tri)) ?_ ?_ ?_
  · norm_num
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [dm,mul_le_mul_of_nonneg_right h.side hs.le]
  · norm_num
    field_simp
    linarith only [mul_le_mul_of_nonneg_right dm (show 0 ≤ a*s by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm dm 2) ht.le,
      mul_le_mul_of_nonneg_right h.iso (sq_nonneg s)]
  intro hi hh
  rcases no_pair_size_lim (by decide : 5 ≤ 5) (filter_subset ..) hi lim hh with e|e
  · have e₀ := Nat.cast_le (α := ℝ) |>.mpr e
    norm_num at e₀
    have e₁ := e₀.trans (mul_le_mul_of_nonneg_left dm (by norm_num))
    apply (pow_le_pow_left₀ (by positivity) e₁ 2).trans
    linarith only [
      mul_le_mul_of_nonneg_right h.three (sq_nonneg s)]
  · have e₀ : ((common X 5 F y z).card:ℝ) ≤ 256 := by
      exact_mod_cast (show (common X 5 F y z).card ≤ 256 from e.trans (by norm_num))
    exact (pow_le_pow_left₀ (by positivity) (e₀.trans hb) 2).trans
      (le_mul_of_one_le_left (sq_nonneg (a*s)) h.one)

end Weighted
end Furedi.Small
