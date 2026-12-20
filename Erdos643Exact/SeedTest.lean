module

public import Erdos643Exact.TripleGreedy

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Arithmetic checks for the near-star exclusion at rank four. -/

@[expose] public section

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

def capFast (v u : ℕ) :=
  let w := v-u
  let z := max 7 ((w-1-1)/2)
  let b := fastChoose u 2
  let f := max (max ((w-1)/2) 9 + b)
    (max (z+u*3) (max (6+u) (z+u) + b))
  (w+1)*(w*f+fastChoose u 3*5)+u*fastChoose v 3

def padFast (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => padFast n j + fastChoose (n-6-2*j) 2

def seedFast (n j : ℕ) :=
  let v := n-1
  let c := fastChoose (v-3-3) 3
  (fastChoose (v-3) 3 - c - (fastChoose (v-2) 3 - c)/4) + padFast (n-3) j

lemma capFast_eq (v u : ℕ) : capFast v u = coverCap v u := by
  simp only [capFast,coverCap,outerCap,fastChoose_eq]

lemma padFast_eq (n j : ℕ) : padFast n j = padSum n j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [padFast,padSum,ih,fastChoose_eq]

lemma seedFast_eq (n j : ℕ) : seedFast n j = seedCost n j := by
  simp only [seedFast,seedCost,forced,padFast_eq,fastChoose_eq]

def seedTest (n t m : ℕ) : Bool :=
  let v := n-1
  decide (v*v < 2*padFast n 2+4*(v/4)) &&
    decide (capFast v 2 < (v-2+1)*(3*padFast n 1+4*(v/4))) &&
    decide (m ≤ seedFast n t) &&
    scan (fun j =>
      decide (capFast v (3+2*j) < (v-(3+2*j)+1)*(3*seedFast n j+4*(v/4)))) t

lemma seed_bound {t m : ℕ} (hn : 24 ≤ X.card)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) (ht : seedTest X.card t m = true) :
    m ≤ (missing X 4 F x).card := by
  simp only [seedTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩ := ht
  simp only [padFast_eq,seedFast_eq,capFast_eq] at e₁ e₂ e₃
  by_cases he : TwoExt (outside F x)
  · exfalso
    have a := double_missing (by omega) hx hu hf hc he
    rcases covered_four (by omega) hx hu hf hc hi h 2 with c|⟨j,hj,hj',c,b⟩
    · omega
    obtain rfl : j = 1 := by omega
    exact e₂.not_ge ((Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 c) _)).trans b)
  rcases greedy_seed hx hu hf he t with ⟨j,hj,U,su,cu,eq,a⟩|⟨U,_,_,a⟩
  · have g := scan_ok e₄ hj
    simp only [decide_eq_true_eq,capFast_eq,seedFast_eq] at g
    have b := cover_count (by omega) hx hu hf hc hi su eq
    rw [cu] at b
    exact (g.not_ge ((Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 a) _)).trans b)).elim
  exact e₃.trans ((Nat.le_add_left ..).trans a)

end Four
end Furedi.Small
