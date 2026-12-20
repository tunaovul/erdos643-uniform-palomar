module

public import Erdos643Exact.TinyCentre

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! An integer tangent to the collision count at degrees two and three. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma round_collision (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) :
    let g := ∑ a ∈ X.erase x, (good F x a).card
    4*g ≤ collisions (outside F x)+6*(X.card-1) := by
  let H := outside F x
  let W := X.erase x
  intro g
  have e (a) : H.filter (fun A => A ∈ good F x a) = good F x a :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr fun _ h => (mem_good.mp h).1)
  have h := pair_count H W (fun A a => A ∈ good F x a)
  simp only [bipartiteBelow,e] at h
  have gg : (∑ a ∈ W, (good F x a).card * ((good F x a).card-1)) ≤ collisions H := by
    rw [← h]
    refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
    let U := W.filter (fun a => A ∈ good F x a ∧ B ∈ good F x a)
    change U.card ≤ hits2 (A ∩ B).card
    rcases U.eq_empty_or_nonempty with hu'|⟨a,ha⟩
    · simp [hu']
    obtain ⟨_,ga,gb⟩ := mem_filter.mp ha
    obtain ⟨b,hb⟩ := good_meet hk hn hx hu hf ga gb
    have h₀ : ({a,b} : Finset V) ⊆ A ∩ B := insert_subset
      (mem_inter.mpr ⟨(mem_good.mp ga).2.1,(mem_good.mp gb).2.1⟩)
      (singleton_subset_iff.mpr (inter_subset_inter (erase_subset ..) (erase_subset ..) hb))
    have e' : a ≠ b := Ne.symm (mem_erase.mp (mem_inter.mp hb).1).1
    rw [hits2,ite_eq_left (show 2 ≤ (A ∩ B).card by simpa [e'] using card_le_card h₀)]
    exact card_le_card fun y hy => mem_inter.mpr
      ⟨(mem_good.mp (mem_filter.mp hy).2.1).2.1,(mem_good.mp (mem_filter.mp hy).2.2).2.1⟩
  apply le_trans _ (Nat.add_le_add_right gg _)
  have p (i : ℕ) : 4*i ≤ i*(i-1)+6 := by
    rcases le_or_gt i 3 with h|h
    · interval_cases i <;> decide
    cases i with
    | zero => decide
    | succ i =>
      rw [Nat.succ_sub_one]
      nlinarith
  have e := sum_le_sum (s := W) (fun a _ => p (good F x a).card)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_comm W.card,
    show W.card = X.card-1 from card_erase_of_mem hx] at e
  exact e

lemma narrow_two (hn : 11 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard 5) (hf : Admissible F)
    (hs : SmallInter (outside F x) 2) :
    let q := (outside F x).card
    let m := (missing X 5 F x).card
    (X.card-10+1)*collisions (outside F x) ≤ 4*(q*m)+2*(m*(m-1)) := by
  have g := short_charge (by omega) hx hu hf hs (by decide) (Or.inl (by decide : 2 ≤ 3))
  simp only [multBound,ite_eq_left (show 2+2 ≤ 5 by decide),mul_one,show 2*5=10 by decide] at g
  have e := low_collisions hs (by decide) (show 1 ≤ X.card-10 by omega)
  unfold lowMass at e
  dsimp only
  omega

end Furedi.Small
