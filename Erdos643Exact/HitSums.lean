module

public import Erdos643Exact.Across

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exact counts for columns and hitCount on all ordered pairs. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

def hitCount (F : Finset (Finset V)) (B : Finset V) :=
  (F.filter (fun A => ¬ Disjoint B A)).card

def hitPair (F : Finset (Finset V)) (y z : V) : ℝ := hitCount F {y,z}

def colSize (X : Finset V) (F : Finset (Finset V)) (y z : V) : ℝ :=
  (col X 4 F y z).card

lemma hit_pair (hu : F ⊆ X.powersetCard 4) (ne : y ≠ z) :
    hitPair F y z = degree F y + degree F z - colSize X F y z := by
  let A := F.filter (y ∈ ·)
  let B := F.filter (z ∈ ·)
  have e : F.filter (fun T => ¬ Disjoint {y,z} T) = A ∪ B := by
    ext T
    simp only [A,B,mem_filter,mem_union,disjoint_insert_left,disjoint_singleton_left]
    tauto
  have h : (F.filter (y ∈ ·)).filter (z ∈ ·) = A ∩ B := by
    ext T; simp [A,B]; tauto
  rw [hitPair,hitCount,e,colSize,count_col hu ne,h,eq_sub_iff_add_eq,← Nat.cast_add,card_union_add_card_inter]
  simp [A,B,degree]

lemma across_size (hu : F ⊆ X.powersetCard 4) :
    across X (colSize X F) = 12*F.card := by
  have h : (∑ y ∈ X, ∑ z ∈ X, colSize X F y z) = 12*F.card := by
    unfold colSize
    simp_rw [← Nat.cast_sum,total_col hu]
    norm_num
    ring
  have e : ∀ y, colSize X F y y = 0 := fun y => by simp [colSize,col]
  rw [across_full] at h
  simpa [e] using h

lemma size_point (hu : F ⊆ X.powersetCard 4) (hx : x ∈ X) :
    ∑ y ∈ X.erase x, colSize X F x y = 3*degree F x := by
  have h := degree_sum ((filter_subset (x ∈ ·) F).trans hu)
  rw [← add_sum_erase _ _ hx,Nat.cast_ofNat] at h
  have e : degree (F.filter (x ∈ ·)) x = degree F x := by simp [degree,filter_filter]
  rw [e] at h
  have g : (∑ y ∈ X.erase x, colSize X F x y) =
      ∑ y ∈ X.erase x, degree (F.filter (x ∈ ·)) y := by
    exact sum_congr rfl fun y hy => by rw [colSize,count_col hu (Ne.symm (mem_erase.mp hy).1)]; rfl
  rw [g]
  unfold degree at *
  linarith only [h]

lemma hit_sum (hu : F ⊆ X.powersetCard 4) :
    across X (hitPair F) = (8*((X.card-1:ℕ):ℝ)-12)*F.card := by
  have e : across X (hitPair F) = across X
      (fun y z => degree F y + degree F z - colSize X F y z) :=
    sum_congr rfl fun y _ => sum_congr rfl fun z hz =>
      hit_pair hu (Ne.symm (mem_erase.mp hz).1)
  rw [e,across_sub,across_add,across_swap X (fun i _ => degree F i),across_left,
    across_size hu,degree_sum hu,Nat.cast_ofNat]
  ring

end Four
end Furedi.Small
