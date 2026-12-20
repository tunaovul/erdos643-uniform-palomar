module

public import Erdos643Exact.TwoTerms

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Soundness of a row for the ranks below 32. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {a b u j : ℕ}

lemma double_weight (hk : 3 ≤ k) (hn : 3*k ≤ n) :
    2 * weight (n-2*k) (k-2) ≤ weight (n-2*k) (k-1) := by
  let c := n-2*k
  have h := Nat.choose_mul_succ_eq (c+(k-2)-1) c
  rw [show c+(k-2)-1+1=c+(k-1)-1 by omega] at h
  change 2 * (c+(k-2)-1).choose c ≤ (c+(k-1)-1).choose c
  apply Nat.le_of_mul_le_mul_right _ (show 0 < c+(k-1)-1-c by omega)
  have e : 2*(c+(k-1)-1-c) ≤ c+(k-1)-1 := by unfold c; omega
  linarith only [h,Nat.mul_le_mul_left ((c+(k-2)-1).choose c) e]

lemma no_heavy_one (hk : 3 ≤ k) (hn : 3*k ≤ X.card)
    (hm : (missing X k F x).card < weight (X.card-2*k) (k-2)) :
    Local.exceptional X k F x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  have h := (mem_filter.mp (mem_filter.mp hy).2).2
  have e : (through (missing X k F x) {y}).card ≤ (missing X k F x).card :=
    card_filter_le .. 
  have d := double_weight hk hn
  omega

lemma lowerQ_le {g : ℕ} (hk : 1 ≤ k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hc : F.card = bound X.card k)
    (hl : a ≤ X.card) (hg : 1 ≤ g) (he : g ≤ h)
    (hw : weight (X.card-2*k) h ≤ (missing X k F x).card) :
    lowerQ a k g ≤ (outside F x).card := by
  rw [lowerQ_eq _ _ hg,outside_eq hk hx hu hc]
  apply Nat.add_le_add _ (Nat.div_le_div_right (by omega))
  apply le_trans _ ((weight_mono _ he).trans hw)
  unfold weight
  rw [Nat.choose_symm_of_eq_add (b := g-1) (by omega),
    Nat.choose_symm_of_eq_add (n := X.card-2*k+g-1) (b := g-1) (by omega)]
  exact Nat.choose_le_choose _ (by omega)

def special (k a b : ℕ) :=
  termFails k 6 (a-2*k) (b-1) (lowerQ a k 5) 4 &&
  exceeds k 7 (a-2*k) (b-1) (lowerQ a k 7) 4 58 &&
  exceeds k 7 (a-2*k) (b-1) (lowerQ a k 7) 5 42

def finishCheck (k a b u j : ℕ) :=
  decide (shortEnd k < a) || decide (k-1 ≤ 2*u) ||
  (decide (j < k) && termFails k (k-u-1) (a-2*k) (b-1) (lowerQ a k ((k+1)/2)) j) ||
  (decide (k=10) && special k a b)

def midCheck (k a b u j : ℕ) :=
  decide (2 ≤ u) && decide (u < k) && decide (3*k+2 ≤ a) &&
  rCheck k a b && wCheck k a b u && finishCheck k a b u j

theorem mid_sound (hk : 10 ≤ k) (ht : k < 32) (hl : a ≤ X.card) (hr : X.card ≤ b)
    (hi : ∀ i ∈ X, Upper (X.erase i) k)
    (test : midCheck k a b u j = true) : Centre X k := by
  simp only [midCheck,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨h₂,hu'⟩,ha⟩,r⟩,w⟩,t⟩ := test
  intro F hu hf hc
  obtain ⟨x,hx,hmax⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have hm := missing_lt (by omega) (by omega) hl hr hu' hi hu hf hc hx hmax r w
  have hm' := lt_of_lt_of_le hm (weight_mono _ (show k-u ≤ k-2 by omega))
  simp only [finishCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,term_fails_iff] at t
  by_cases hv : shortEnd k < a
  · exact local_short hk ht (by omega) hx hu hf hc (no_heavy_one (by omega) (by omega) hm')
      (by omega) hm'
  by_contra! hm₂
  obtain ⟨h,hg,hh,hs,hw⟩ := large_intersection_ten hk (by omega) hx hu hf hc hm₂
  have hb : h < k-u := lt_of_not_ge (fun e => hm.not_ge ((weight_mono _ e).trans hw))
  have q := fun {g : ℕ} (hp : 1 ≤ g) (e : g ≤ h) =>
    lowerQ_le (by omega) hx hu hc hl hp e hw
  have p := lowerQ_pos (show 1 ≤ k by omega) (show 2*k+1 ≤ a by omega)
  rcases t with ((t|t)|⟨hj,t⟩)|⟨e,t⟩
  · contradiction
  · omega
  · have hs' : SmallInter (outside F x) (k-u-1) :=
      fun _ _ hA hB ne => (hs hA hB ne).trans (by omega)
    exact t (one_term (by omega) (by omega) hx hu hf hc hs' (by omega) hj (by omega)
      (by omega) (q (by omega) (by omega)) (p _))
  · simp only [special,Bool.and_eq_true,term_fails_iff] at t
    rcases le_or_gt h 6 with h₆|h₇
    · have hs' : SmallInter (outside F x) 6 :=
        fun _ _ hA hB ne => (hs hA hB ne).trans h₆
      exact t.1.1 (one_term (by omega) (by omega) hx hu hf hc hs' (by omega) (by omega)
        (by omega) (by omega) (q (by omega) (by omega)) (p _))
    · have hs' : SmallInter (outside F x) 7 :=
        fun _ _ hA hB ne => (hs hA hB ne).trans (by omega)
      exact two_terms (by omega) (by omega) hx hu hf hc hs' (by omega) (by omega) (by omega)
        (by decide) (by decide) (by omega) (by omega) (q (by omega) h₇) (p _) t.1.2 t.2

end Furedi.Small
