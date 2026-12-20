module

public import Erdos643Exact.EightFirst

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Compare several weighted terms against percentages of gamma.
Zero entries require no evaluation of binomial coefficients. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {c v z : ℕ}

def termList (k h c v z : ℕ) (f : ℕ → ℕ) :=
  decide (100 ≤ ((List.range k).map f).sum) &&
    scan (fun j => decide (f j = 0) || exceeds k h c v z j (f j)) k

lemma many_terms (hk : 1 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hs : SmallInter (outside F x) h) (hh : h < k)
    (hc' : c ≤ X.card-2*k) (hv : X.card-1 ≤ v)
    (hz : z ≤ (outside F x).card) (hp : 1 ≤ z)
    {f : ℕ → ℕ} (test : termList k h c v z f = true) : False := by
  have e : ∀ j, ((List.range j).map f).sum = ∑ i ∈ range j, f i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih]; simp
  simp only [termList,Bool.and_eq_true,decide_eq_true_eq,e] at test
  have g := weighted_bound hk hn hx hu hf (hp.trans hz) hs hh
  have hg : 0 ≤ gamma k h := div_nonneg (J_pos hk).le (Nat.cast_nonneg _)
  have hm : (missing X k F x).card < (outside F x).card := by
    rw [outside_eq hk hx hu hc]
    exact Nat.lt_add_of_pos_right (Nat.div_pos (by omega) hk)
  have gp : 0 < gamma k h := div_pos (J_pos hk) (Nat.cast_pos.mpr (cliqueSize_pos hh))
  have g' := g.trans_lt (show gamma k h * (missing X k F x).card / (outside F x).card <
      gamma k h by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (hp.trans hz))]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hm) gp)
  have s : 100 * gamma k h ≤ 100 * weightedSum (X.card-1) k (X.card-2*k) (outside F x).card := by
    have h' : (100:ℝ) ≤ ∑ i ∈ range k, (f i:ℝ) := by exact_mod_cast test.1
    apply le_trans (mul_le_mul_of_nonneg_right h' hg)
    rw [sum_mul,weightedSum,mul_sum]
    apply sum_le_sum
    intro j hj
    have g := scan_ok test.2 (mem_range.mp hj)
    rw [Bool.or_eq_true,decide_eq_true_eq] at g
    rcases g with g|g
    · rw [g,Nat.cast_zero,zero_mul]
      unfold codegreeTerm
      positivity
    exact (exceeds_sound (mem_range.mp hj) hh hc' hv hz hp (by omega) g).le
  linarith only [s,g']

end Furedi.Small
