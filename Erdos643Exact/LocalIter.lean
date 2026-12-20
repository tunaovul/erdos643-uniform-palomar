module

public import Erdos643Exact.LocalRounding

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Iterate the local degree recurrence downwards from a given maximum
intersection. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Spectral
variable {v u a b d i t l : ℕ} {H : Finset (Finset V)}

def heavyCost (k v t i : ℕ) :=
  unitCost k v i (2*fastChoose (k-1) (i-1)) (fastChoose (k-i+t) t)

lemma bucket_cost (hk : 1 ≤ k) (hv : 2*k ≤ v) (hn : v ≤ X.card-1)
    (hu : F ⊆ X.powersetCard k) (hs : SmallInter (outside F x) h)
    (hh : h+t < k) (hi : 2 ≤ i) (hit : t < i) (hik : i ≤ k)
    {I : Finset V} (he : I.card = i) :
    localScale*(X.card-1)*(tails (outside F x) I ∩ heavy X k F x i).card ≤
      heavyCost k v t i * (missing X k F x).card := by
  have hp := heavy_packed hu hs he hh hit hik
  have hb := Nat.choose_pos (show t ≤ k-i+t by omega)
  have e := unitCost_spec (a := 2*(k-1).choose (i-1)) hi hk hv hn hb
  have hw := vWeight_pos (v := X.card-1) (k := k) (i := i) (by omega)
  rw [vWeight,Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at e hw
  rw [heavyCost,fastChoose_eq,fastChoose_eq]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hb hw)
  linarith only [Nat.mul_le_mul_left (localScale*(X.card-1)) hp,
    Nat.mul_le_mul_right (missing X k F x).card e]

def localIter (k v t i : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => heavyCost k v t i + (k-i)*localIter k v t (i+1) l

lemma inter_top (hs : SmallInter H h) (hi : h < i) : maxThrough H i ≤ 1 := by
  apply maxThrough_le
  intro I he
  apply card_le_one.mpr
  intro A ha B hb
  by_contra ne
  obtain ⟨ha,ia⟩ := mem_through.mp ha
  obtain ⟨hb,ib⟩ := mem_through.mp hb
  exact hi.not_ge (he.ge.trans ((card_le_card (subset_inter ia ib)).trans (hs ha hb ne)))

lemma iter_spec (hk : 1 ≤ k) (hv : 2*k ≤ v) (hn : v ≤ X.card-1)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hs : SmallInter (outside F x) h) (hh : h+t < k)
    (hi : 2 ≤ i) (hit : t < i) (hl : i+l = h+1) :
    localScale*(X.card-1)*(maxThrough (outside F x) i-1) ≤
      localIter k v t i l * (missing X k F x).card := by
  induction l generalizing i with
  | zero =>
    rw [Nat.sub_eq_zero_of_le (inter_top hs (by omega : h < i)),mul_zero]
    exact Nat.zero_le _
  | succ l ih =>
    have e := ih (show 2 ≤ i+1 by omega) (by omega) (by omega)
    let H := outside F x
    let L := (H.biUnion id).powersetCard i
    rcases L.eq_empty_or_nonempty with e'|e'
    · have h₀ : maxThrough H i = 0 := by unfold L at e'; simp [maxThrough,e']
      change localScale*(X.card-1)*(maxThrough H i-1) ≤ _
      rw [h₀]; simp
    obtain ⟨I,hI,hm⟩ := L.exists_max_image (fun I => (through H I).card) e'
    have hc := (mem_powersetCard.mp hI).2
    have he : maxThrough H i ≤ (through H I).card := Finset.sup_le hm
    have h₁ := (Nat.sub_le_sub_right he 1).trans (branch_at (by omega) hx hu hf hc (by omega) (by omega))
    have h₂ := bucket_cost hk hv hn hu hs hh hi hit (by omega) hc
    rw [localIter]
    unfold H at he h₁
    linarith only [Nat.mul_le_mul_left (localScale*(X.card-1)) h₁,h₂,
      Nat.mul_le_mul_left (k-i) e]

def localCoeff (k v t g h i : ℕ) :=
  localIter k v t i (h+1-i) + unitCost k v g 1 1

lemma coeff_spec (hk : 1 ≤ k) (hv : 2*k ≤ v) (hn : v ≤ X.card-1)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hs : SmallInter (outside F x) h) (hh : h+t < k)
    {g : ℕ} (hg : 2 ≤ g) (hm : weight (X.card-2*k) g ≤ (missing X k F x).card)
    (hi : 2 ≤ i) (hit : t < i) (hih : i ≤ h+1) :
    localScale*(X.card-1)*maxThrough (outside F x) i ≤
      localCoeff k v t g h i * (missing X k F x).card := by
  have e := iter_spec hk hv hn hx hu hf hs hh hi hit (Nat.add_sub_of_le hih)
  have f := unitCost_spec (a := 1) hg hk hv hn (show 0 < 1 by decide)
  rw [mul_one,mul_one,vWeight,Nat.sub_add_cancel (show 1 ≤ X.card by omega)] at f
  have he : maxThrough (outside F x) i ≤ maxThrough (outside F x) i-1+1 := by omega
  unfold localCoeff
  linarith only [e,f.trans (Nat.mul_le_mul_left _ hm),
    Nat.mul_le_mul_left (localScale*(X.card-1)) he]

end Furedi.Small
