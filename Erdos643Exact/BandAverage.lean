module

public import Erdos643Exact.FiveBand

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The affine inequality cannot hold for every trace through x. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

namespace Middle
variable {N w u : ℕ} {R D M b t y d e q B C Z I L P : ℝ}

variable {i : ℕ} {l r : ℝ}

lemma band_average (hn : 106 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hc : F.card = bound X.card 5)
    (hs : s = S X.card 5) (hN : N = X.card-4)
    (hq : q = (outside F x).card) (hd : 0 < d) (hC : 75 ≤ C*((X.card-1:ℕ):ℝ))
    (h : ∀ T ∈ traces X 5 {x}, d*s*(((through F T).card:ℝ)/N) <
      d*s-(C+d)*q+5*pointSum (degree (outside F x)) (T \ {x})) : False := by
  have hp : 0 < s := hs.symm ▸ S_pos (by omega)
  have pN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  let G := traces X 5 {x}
  have hg : G.Nonempty := by
    apply card_pos.mp
    rw [show G = traces X 5 {x} from rfl,traces,through,
      card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx) (by simp)]
    exact Nat.choose_pos (by simp; omega)
  have ex : s-q ≤ degree F x := by
    have g := degree_outside F x
    rw [hc,bound,Nat.cast_add,← S,← hs,← hq] at g
    linarith only [g,Nat.cast_nonneg (α := ℝ) ((X.card-1)/5)]
  have ha : Dense X 5 F {x} ((s-q)/s) := by
    rw [dense_point (by decide) hx,← hs,div_mul_cancel₀ _ hp.ne']
    exact ex
  have av := average_dense hu (by decide) ha
  rw [show X.card-(5-1)=N by omega] at av
  have aa := mul_le_mul_of_nonneg_left av (show 0 ≤ d*s/N by positivity)
  have aa' : d*(s-q)*G.card ≤ (d*s/N)*(∑ T ∈ G, ((through F T).card:ℝ)) := by
    apply le_trans _ aa
    unfold G
    exact le_of_eq (by field_simp)
  have b := trace_budget (k := 5) (d := C*q/5) (singleton_subset_iff.mpr hx) (by simp)
    (f := degree (outside F x)) (fun _ _ => degree_nonneg ..) (by simp; omega) (by
      rw [sdiff_singleton_eq_erase,degree_sum (outside_sub hu),← hq,card_singleton]
      have pq : 0 ≤ q := hq.symm ▸ Nat.cast_nonneg _
      norm_num only [show 5-1-1=3 by decide,Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_right hC pq])
  have e := sum_lt_sum_of_nonempty hg h
  simp only [← mul_sum,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul] at e
  rw [← mul_div_assoc,mul_div_right_comm] at e
  unfold G at *
  linarith only [e,b,aa']

end Middle
end Furedi.Small
