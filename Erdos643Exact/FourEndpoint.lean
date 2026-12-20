module

public import Erdos643Exact.TwinGreedy

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The endpoint counts needed before the rank-four column estimates. -/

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

open Rect
variable {a b c d e g l u z : ℝ}

lemma endpoint_four (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) (t : ℕ) :
    let m := (missing X 4 F x).card
    let v := X.card-1
    padSum X.card t ≤ m ∨ ∃ j, 1 ≤ j ∧ j < t ∧ padSum X.card j ≤ m ∧
      (v-2*j+1)*(3*m+4*(v/4)) ≤ ordinaryCap v (2*j) := by
  intro m v
  rcases pad_greedy hx hu hf t with ⟨j,hj,U,su,cu,he,hm⟩|⟨U,su,cu,hm⟩
  · have a := ordinary_count hn hx hu hf hc hi su he
    rw [cu] at a
    right
    refine ⟨j,?_,hj,hm,a⟩
    by_contra! g
    have e : U = ∅ := card_eq_zero.mp (by omega)
    rw [e,sdiff_empty] at he
    apply h
    apply local_four hn (erasure_upper (by omega) hi) hx hu hf hc
    by_contra t
    obtain ⟨p,hp,q,hq,ne,A,ha,B,hb,pa,qb,eq⟩ := twin_exists (outside_sub hu) t
    exact ne (he ha hb (mem_inter.mpr ⟨pa,hp⟩) (mem_inter.mpr ⟨qb,hq⟩) eq)
  exact Or.inl ((Nat.le_add_left ..).trans hm)

def Early (n m : ℕ) : Prop :=
  let w := (n-6).choose 2
  let v := n-1
  let cand := fun j => padSum n j ≤ m ∧ (v-2*j+1)*(3*m+4*(v/4)) ≤ ordinaryCap v (2*j)
  (w+(n-8).choose 2 ≤ m ∨ 3*w ≤ 2*max 7 ((n-4)/2)+(n-3)/2+2*m) ∧
    (padSum n 3 ≤ m ∨ cand 1 ∨ cand 2)

lemma early_four (hn : 11 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) : Early X.card (missing X 4 F x).card := by
  refine ⟨four_threshold hn hx hu hf hc hi h,?_⟩
  rcases endpoint_four hn hx hu hf hc hi h 3 with g|⟨j,hj,hj',g⟩
  · exact Or.inl g
  right
  interval_cases j
  · exact Or.inl g
  exact Or.inr g

end Four
end Furedi.Small
