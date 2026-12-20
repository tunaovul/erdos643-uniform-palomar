module

public import Erdos643Exact.DeleteRatio

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A crossing bound retaining the exact sum of the off-centre excesses.
The sum of squares is estimated on the star side. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

lemma cross_linear (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k) :
    let v := ((X.card-1:ℕ):ℝ)
    let p := ((k-1:ℕ):ℝ)
    let d := degree F x
    let s := S X.card k
    (s-d)*((v-p*p)*d-p*s) ≤ v*P X.card k*D X.card k+p*k*blocks X.card k*s := by
  intro v p d s
  let L := s - B X.card k
  let G := atPoint F x
  let Y := X.erase x
  have h : (∑ i ∈ Y, (degree G i * degree (outside F x) i + (degree G i)^2)) ≤
      ∑ i ∈ Y, L * (degree G i + (degree F i-L)) := by
    apply sum_le_sum
    intro i hii
    obtain ⟨ne,hi'⟩ := mem_erase.mp hii
    have he := star_filter_card (by omega) (by omega : k ≤ X.card) hx hi'
    rw [ite_eq_right ne,add_zero] at he
    have gl : degree G i ≤ L := (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter (i ∈ ·) (filter_subset_filter (x ∈ ·) hu)))).trans_eq he
    have hm : 0 ≤ degree F i-L := sub_nonneg.mpr (degree_lower hi hu hf hc hi')
    unfold G at *
    linarith only [mul_le_mul_of_nonneg_right gl hm,
      congrArg (fun t => t*degree (atPoint F x) i) (degree_split F x i)]
  have c : Y.card = X.card-1 := card_erase_of_mem hx
  have e : ∑ i ∈ Y, degree G i = p*d := sum_atPoint (by omega) hx hu
  have h₁ : ∑ i ∈ Y, (degree F i-L) = s-d+k*blocks X.card k := by
    unfold Y
    rw [sum_erase_eq_sub hx,sum_sub_distrib,degree_sum hu,hc,← M,sum_const,nsmul_eq_mul]
    unfold L s d
    linarith only [total_excess (show 1 ≤ k by omega) (show k+1 ≤ X.card by omega)]
  have g := sq_sum_le_card_mul_sum_sq (s := Y) (f := degree G)
  rw [c,e] at g
  have h₂ : v*L = p*s := by
    have hh := Local.incidence_ratio (show 1 ≤ k-1 by omega) (show k-1 ≤ X.card-1 by omega)
    rw [show k-1-1=k-2 by omega,show X.card-1-1=X.card-2 by omega] at hh
    rw [show L = S X.card k-B X.card k from rfl,S_sub_B (by omega) (by omega)]
    exact hh
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,e,h₁] at h
  have h₃ : (s-d)*d ≤ P X.card k*D X.card k+
      ∑ i ∈ Y, degree G i * degree (outside F x) i := by
    apply le_trans _ (cross_lower (by omega) hx hu hf)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have aux := degree_outside F x
    rw [hc,bound,Nat.cast_add] at aux
    unfold d s S
    linarith only [aux,Nat.cast_nonneg (α := ℝ) ((X.card-1)/k)]
  have hv : 0 ≤ v := Nat.cast_nonneg _
  change (p*d)^2 ≤ v*_ at g
  linarith only [mul_le_mul_of_nonneg_left h hv,mul_le_mul_of_nonneg_left h₃ hv,g,
    congrArg (fun t => t*(p*d+(s-d+k*blocks X.card k))) h₂]

end Furedi.Small
