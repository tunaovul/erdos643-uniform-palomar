module

public import Erdos643Exact.HitSums

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exact means for the part of the family through x. -/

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

def core (F : Finset (Finset V)) (x : V) := F.filter (x ∈ ·)

lemma hit_split (F : Finset (Finset V)) (x : V) (B : Finset V) :
    hitCount F B = hitCount (core F x) B + hitCount (outside F x) B := by
  unfold hitCount core outside
  conv_rhs => rw [filter_comm,filter_comm (p := fun A => x ∉ A)]
  exact (card_filter_add_card_filter_not _).symm

lemma core_sum (hu : F ⊆ X.powersetCard 4) (hx : x ∈ X) :
    across (X.erase x) (hitPair (core F x)) = (6*((X.card-1:ℕ):ℝ)-12)*degree F x := by
  have h := hit_sum ((show core F x ⊆ F from filter_subset ..).trans hu)
  have e (y : V) : hitPair (core F x) x y = degree F x ∧
      hitPair (core F x) y x = degree F x := by
    have g (T : Finset V) (ht : T ∈ core F x) : x ∈ T := (mem_filter.mp ht).2
    unfold hitPair hitCount
    have eq (B : Finset V) (hb : x ∈ B) : (core F x).filter (fun T => ¬ Disjoint B T) = core F x :=
      filter_true_of_mem (fun T h d => disjoint_left.mp d hb (g T h))
    rw [eq {x,y} (by simp),eq {y,x} (by simp)]
    exact ⟨rfl,rfl⟩
  rw [across_erase hx] at h
  simp_rw [fun y => (e y).1,fun y => (e y).2,sum_const,nsmul_eq_mul,card_erase_of_mem hx] at h
  rw [show ((core F x).card:ℝ) = degree F x from rfl] at h
  linarith only [h]

lemma core_size (hu : F ⊆ X.powersetCard 4) (hx : x ∈ X) :
    across (X.erase x) (colSize X (core F x)) = 6*degree F x := by
  have h := across_size ((show core F x ⊆ F from filter_subset ..).trans hu)
  rw [across_erase hx] at h
  have e : (∑ y ∈ X.erase x, colSize X (core F x) y x) =
      ∑ y ∈ X.erase x, colSize X (core F x) x y :=
    sum_congr rfl fun y _ => by rw [colSize,colSize,col_comm]
  rw [e,size_point ((show core F x ⊆ F from filter_subset ..).trans hu) hx] at h
  have a : degree (core F x) x = degree F x := by simp [core,degree,filter_filter]
  rw [a,show ((core F x).card:ℝ) = degree F x from rfl] at h
  linarith only [h]

lemma core_col (ne : y ≠ x) (ne' : z ≠ x) :
    col X 4 (core F x) y z = (col X 4 F y z).filter (x ∈ ·) := by
  ext A
  simp only [col,core,mem_filter,mem_insert,Ne.symm ne,Ne.symm ne',false_or]
  tauto

end Four
end Furedi.Small
