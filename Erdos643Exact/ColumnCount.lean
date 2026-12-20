module

public import Erdos643Exact.ColumnMoments

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting splits into one row and two ordered points. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Columns
open Spectral
variable {V : Type*} [DecidableEq V] {X A B : Finset V} {F : Finset (Finset V)}
    {k : ℕ} {w y z : V} {s : ℝ}

lemma count_col (hu : F ⊆ X.powersetCard k) (hne : w ≠ y) :
    (col X k F w y).card = ((F.filter (w ∈ ·)).filter (y ∈ ·)).card := by
  apply card_bij (fun A _ => insert y (insert w A))
  · intro A ha
    have h := (mem_filter.mp ha).2.2.2.2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,by simp⟩,by simp⟩
  · intro A ha B hb e
    obtain ⟨_,_,wa,ya,_⟩ := mem_filter.mp ha
    obtain ⟨_,_,wb,yb,_⟩ := mem_filter.mp hb
    simpa [wa,ya,wb,yb,hne.symm] using
      congrArg (fun A : Finset V => (A.erase y).erase w) e
  · intro B hb
    obtain ⟨hb,yb⟩ := mem_filter.mp hb
    obtain ⟨hb,wb⟩ := mem_filter.mp hb
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hu hb)
    have we : w ∈ B.erase y := mem_erase.mpr ⟨hne,wb⟩
    have e : insert y (insert w ((B.erase y).erase w)) = B := by
      rw [insert_erase we,insert_erase yb]
    exact ⟨_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans
      ((erase_subset ..).trans hs),by rw [card_erase_of_mem we,card_erase_of_mem yb,hc]; omega⟩,
      hne,by simp,by simp,by rwa [e]⟩,e⟩

lemma total_col (hu : F ⊆ X.powersetCard k) :
    (∑ w ∈ X, ∑ y ∈ X, (col X k F w y).card) = F.card*k*(k-1) := by
  rw [← sum_degrees hu,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have h := sum_degrees (k := k) (X := X) ((filter_subset (w ∈ ·) F).trans hu)
  rw [← add_sum_erase _ _ hw] at h ⊢
  have e : deg (F.filter (w ∈ ·)) w = deg F w := by simp [deg,filter_filter]
  rw [e] at h
  have he : col X k F w w = ∅ := by simp [col]
  rw [he,card_empty,zero_add]
  have e' : (∑ y ∈ X.erase w, (col X k F w y).card) =
      ∑ y ∈ X.erase w, deg (F.filter (w ∈ ·)) y :=
    sum_congr rfl fun y hy => count_col hu (Ne.symm (mem_erase.mp hy).1)
  rw [e',Nat.mul_sub,Nat.mul_one]
  unfold deg at *
  omega

lemma entries_factor {a b : ℕ} (hk : 4 ≤ k) (hn : k ≤ X.card)
    (h0 : 10000*a ≤ b*b) (h1 : b*X.card ≤ 1000*(X.card-(k-1))) (hu : F ⊆ X.powersetCard k)
    (hc : F.card = bound X.card k) (he : (X.card:ℝ)*s = X.card.choose (k-2)) :
    ((a:ℝ)/100) * (X.card:ℝ)^2 * k * s ≤
      ∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card : ℝ) := by
  have h₁ := Nat.choose_succ_right_eq X.card (k-1)
  have h₂ := Nat.choose_succ_right_eq X.card (k-2)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h₁
  rw [show k-2+1=k-1 by omega] at h₂
  have h₃ : X.card * (X.card-1).choose (k-1) = X.card.choose k * k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ X.card by omega),
      Nat.sub_add_cancel (show 1 ≤ k by omega)] using Nat.add_one_mul_choose_eq (X.card-1) (k-1)
  have h : X.card * ((X.card-1).choose (k-1)*k*(k-1)) =
      X.card.choose (k-2) * (X.card-(k-2)) * (X.card-(k-1)) * k := by
    rw [← mul_assoc,← mul_assoc,h₃]
    rw [h₁,← h₂]; ring
  have h2 : b*X.card ≤ 1000*(X.card-(k-2)) :=
    h1.trans (Nat.mul_le_mul_left _ (by omega))
  have d : a*X.card^2 * X.card.choose (k-2) * k ≤ 100*X.card*(F.card*k*(k-1)) := by
    have g : (X.card-1).choose (k-1) ≤ F.card := by rw [hc,bound]; exact Nat.le_add_right ..
    have i := Nat.mul_le_mul_right (X.card.choose (k-2)*k) (Nat.mul_le_mul h2 h1)
    have l := Nat.mul_le_mul_left X.card (Nat.mul_le_mul_right (k-1) (Nat.mul_le_mul_right k g))
    linarith only [i,l,h,Nat.mul_le_mul_right (X.card^2*X.card.choose (k-2)*k) h0]
  have m : (a:ℝ)*(X.card:ℝ)^2 * (X.card.choose (k-2) : ℝ)*k ≤
      100*(X.card:ℝ)*((F.card:ℝ)*k*((k-1:ℕ):ℝ)) := by exact_mod_cast d
  rw [← he] at m
  simp_rw [← Nat.cast_sum]
  rw [total_col hu,Nat.cast_mul,Nat.cast_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X.card by exact_mod_cast (show 0 < X.card by omega))
  linarith only [m]

lemma entries (hk : 4 ≤ k) (hn : 280*k ≤ X.card) (hu : F ⊆ X.powersetCard k)
    (hc : F.card = bound X.card k) (he : (X.card:ℝ)*s = X.card.choose (k-2)) :
    99/100 * (X.card:ℝ)^2 * k * s ≤
      ∑ w ∈ X, ∑ y ∈ X, ((col X k F w y).card : ℝ) := by
  simpa only [Nat.cast_ofNat] using entries_factor hk (by omega) (a := 99) (b := 996)
    (by decide) (by omega) hu hc he

end Furedi.Columns
