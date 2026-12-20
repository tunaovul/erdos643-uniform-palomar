module

public import Erdos643Exact.TailPacking

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Applying the improved count to the recurrence for the maximum degree
of an i-set. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {i t : ℕ} {I : Finset V}

lemma branch_at (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hi : I.card = i)
    (hp : 1 ≤ i) (hik : i < k) :
    (through (outside F x) I).card - 1 ≤ (tails (outside F x) I ∩ heavy X k F x i).card +
      (k-i) * (maxThrough (outside F x) (i+1) - 1) := by
  let T := through (outside F x) I
  let P := fun A => A \ I ∈ heavy X k F x i
  have h₁ : (T.filter P).card ≤ (tails (outside F x) I ∩ heavy X k F x i).card := by
    apply card_le_card_of_injOn (· \ I)
    · exact fun A ha => mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,
        (mem_filter.mp ha).2⟩
    · exact fun _ ha _ hb e => sdiff_inj (mem_through.mp (mem_filter.mp ha).1).2
        (mem_through.mp (mem_filter.mp hb).1).2 e
  have h₂ : (T.filter fun A => ¬ P A).card ≤
      1 + (k-i) * (maxThrough (outside F x) (i+1) - 1) := by
    apply light_branch (outside_sub hu) hi (filter_subset ..)
    intro A ha B hb
    obtain ⟨fa,la⟩ := mem_filter.mp ha
    obtain ⟨fb,lb⟩ := mem_filter.mp hb
    exact light_meet hn hx hu hf hi hp hik fa fb la lb
  change T.card - 1 ≤ _
  have := card_filter_add_card_filter_not (s := T) P
  omega

def scaledDegree (H : Finset (Finset V)) (k i t : ℕ) :=
  (maxThrough H i - 1) * (k-i+t).choose t

lemma scaled_step (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hs : SmallInter (outside F x) h) (hh : h+t < k) (hit : t < i) (hik : i < k) :
    scaledDegree (outside F x) k i t * weight (X.card-2*k) i ≤
      2*((missing X k F x).card * (k-1).choose (i-1)) +
      (k-i+t) * scaledDegree (outside F x) k (i+1) t * weight (X.card-2*k) i := by
  let H := outside F x
  let L := (H.biUnion id).powersetCard i
  rcases L.eq_empty_or_nonempty with h₀|h₀
  · have e : maxThrough H i = 0 := by unfold L at h₀; simp [maxThrough,h₀]
    change scaledDegree H _ _ _ * _ ≤ _
    simp [scaledDegree,e]
  obtain ⟨I,hI,hm⟩ := L.exists_max_image (fun I => (through H I).card) h₀
  have hi := (mem_powersetCard.mp hI).2
  have he : maxThrough H i ≤ (through H I).card := Finset.sup_le hm
  have h₁ := (Nat.sub_le_sub_right he 1).trans (branch_at hn hx hu hf hi (by omega) hik)
  have h₂ := heavy_packed hu hs hi hh hit hik.le
  have h₃ := Nat.choose_mul_succ_eq (k-(i+1)+t) t
  rw [show k-(i+1)+t+1=k-i+t by omega,show k-i+t-t=k-i by omega] at h₃
  unfold scaledDegree
  have e := Nat.mul_le_mul_right (weight (X.card-2*k) i) (Nat.mul_le_mul_right
    ((k-i+t).choose t) h₁)
  unfold H at *
  linarith only [h₂,e,congrArg (fun a => a * (maxThrough (outside F x) (i+1) - 1) *
    weight (X.card-2*k) i) h₃]

lemma scaled_geometric (hn : 3*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hs : SmallInter (outside F x) h) (hh : h+t < k) (ht : t ≤ 2)
    {r A : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ A)
    (hp : ((k-1:ℕ):ℝ) ≤ r * (((X.card-2*k:ℕ):ℝ)+1))
    (hA : 2 + ((k-3+t:ℕ):ℝ)*r*A ≤ A) (hi : 3 ≤ i) (hik : i ≤ k) :
    (scaledDegree (outside F x) k i t : ℝ) ≤ A*r^(i-1)*(missing X k F x).card := by
  induction hik using Nat.decreasingInduction with
  | self =>
    rw [scaledDegree,Nat.sub_eq_zero_of_le (maxThrough_full (outside_sub hu)),zero_mul,Nat.cast_zero]
    positivity
  | of_succ j hj ih =>
    have hw : (0:ℝ) < weight (X.card-2*k) j := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have e := Nat.cast_le (α := ℝ) |>.mpr (scaled_step (by omega) hx hu hf hs hh
      (show t < j by omega) hj)
    simp only [Nat.cast_add (m := 2*((missing X k F x).card * (k-1).choose (j-1))),Nat.cast_mul,Nat.cast_ofNat] at e
    have g := geometric_weight (show k ≤ X.card-2*k by omega) (show 2 ≤ j by omega) hr hp
    have ih' := ih (by omega)
    rw [Nat.add_sub_cancel,show r^j=r^(j-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at ih'
    have hA' : 2+((k-j+t:ℕ):ℝ)*r*A ≤ A := by
      apply le_trans _ hA
      gcongr
    let m := ((missing X k F x).card:ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    apply le_of_mul_le_mul_right _ hw
    apply e.trans
    have e₁ := mul_le_mul_of_nonneg_left g hm
    have e₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih'
      (Nat.cast_nonneg (α := ℝ) (k-j+t))) hw.le
    have e₃ := mul_le_mul_of_nonneg_right hA'
      (show 0 ≤ r^(j-1)*m*weight (X.card-2*k) j by positivity)
    unfold m at *
    linarith only [e₁,e₂,e₃]

end Furedi.Small
