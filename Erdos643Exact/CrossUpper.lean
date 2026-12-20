module

public import Erdos643Exact.StarCross

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Bound the crossing intersections by the sum of squares of degree excesses. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma sum_atPoint (hk : 1 ≤ k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) :
    ∑ i ∈ X.erase x, degree (atPoint F x) i = ((k-1:ℕ):ℝ)*degree F x := by
  have h : atPoint F x ⊆ X.powersetCard k := (filter_subset ..).trans hu
  have e : degree (atPoint F x) x = degree F x := by
    simp [degree,atPoint,filter_filter]
  rw [sum_erase_eq_sub hx,degree_sum h,e,Nat.cast_sub hk,Nat.cast_one]
  change (k:ℝ)*degree F x - degree F x = _
  ring

lemma degree_split (F : Finset (Finset V)) (x i : V) :
    degree (atPoint F x) i + degree (outside F x) i = degree F i := by
  unfold degree atPoint outside
  rw [← Nat.cast_add]
  simp only [filter_filter]
  rw [show (F.filter fun A => x ∈ A ∧ i ∈ A) = (F.filter (i ∈ ·)).filter (x ∈ ·) by
    simp [filter_filter,and_comm],show (F.filter fun A => x ∉ A ∧ i ∈ A) =
    (F.filter (i ∈ ·)).filter (x ∉ ·) by simp [filter_filter,and_comm]]
  rw [card_filter_add_card_filter_not]

lemma cross_upper (hk : 5 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : MaxDegree F X x) :
    let S₀ := S X.card k
    let L := S₀ - B X.card k
    let d := degree F x
    ((outside F x).card:ℝ)*d ≤ P X.card k * D X.card k +
      L*(((k-1:ℕ):ℝ)*d) + (d-L)*(S₀-(d-L))/4 := by
  intro S₀ L d
  have hp : 0 < S₀ := S_pos (by omega)
  have hd : 0 ≤ d-L := sub_nonneg.mpr (degree_lower hi hu hf hc hx)
  have h : (∑ i ∈ X.erase x, degree (atPoint F x) i * degree (outside F x) i) ≤
      ∑ i ∈ X.erase x, (L*degree (atPoint F x) i + ((d-L)/4)*(degree F i - L)) := by
    refine sum_le_sum fun i hii => ?_
    have hh := (mem_erase.mp hii).2
    have hp' : 0 ≤ degree F i-L := sub_nonneg.mpr (degree_lower hi hu hf hc hh)
    have hl : degree F i ≤ d := hm i hh
    linarith only [mul_le_mul_of_nonneg_right hl hp',
      sq_nonneg (2*degree (atPoint F x) i-(degree F i-L)),
      congrArg (fun t => t*degree (atPoint F x) i) (degree_split F x i)]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_atPoint (by omega) hx hu] at h
  have e : ∑ i ∈ X, (degree F i - L) ≤ S₀ := by
    have e' := surplus_sum hk hn hu hc
    unfold surplus at e'
    rw [← sum_div,div_le_iff₀ hp,one_mul] at e'
    exact e'
  rw [sum_erase_eq_sub (f := fun i => degree F i - L) hx] at h
  unfold d at *
  linarith only [h,cross_lower (by omega) hx hu hf,mul_le_mul_of_nonneg_left e hd]

end Furedi.Small
