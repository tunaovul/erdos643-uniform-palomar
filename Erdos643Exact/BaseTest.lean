module

public import Erdos643Exact.Cap

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A kernel-computable test for the first range below rank 32. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | t+1 => f t && scan f t

lemma scan_ok {f : ℕ → Bool} {t i : ℕ} (h : scan f t = true) (hi : i < t) : f i = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|l
    · exact h.1
    · exact ih h.2 l

def lowerQ (n k h : ℕ) := fastChoose (n-2*k+h-1) (h-1) + (n-1)/k

lemma lowerQ_eq (n k : ℕ) (hh : 1 ≤ h) :
    lowerQ n k h = weight (n-2*k) h + (n-1)/k := by
  rw [lowerQ,fastChoose_eq,weight,Nat.choose_symm_of_eq_add (a := h-1)
    (b := n-2*k) (by omega)]

def termFails (k h c v z j : ℕ) : Bool :=
  let L := fastChoose (2*k-2-h) (k-1-h) * fastChoose (c-1) j * fastChoose k (j+1)
  decide (fastChoose (2*k-1) k * fastChoose v (j+1) * z + L*fastChoose v (j+1) <
    L * fastChoose k (j+1) * z)

lemma term_fails_iff (k h c v z j : ℕ) :
    termFails k h c v z j = true ↔ ¬ TermTest k h c v z j := by
  simp [termFails,TermTest,fastChoose_eq,cliqueSize]

def baseCheck (k n h : ℕ) : Bool :=
  let z := lowerQ n k h
  decide (cap n k < z) || decide ((n-1)*(k+(z-1)*h) < z*k^2) ||
    termFails k h (n-2*k) (n-1) z 1

def baseRow (k n : ℕ) : Bool :=
  decide (initial n k < den n k + (n-1)/k) &&
  decide (nextCap n k (initial n k) < den n k + (n-1)/k) &&
  scan (fun i => baseCheck k n (i+2)) (k-2)

lemma peak (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hm : 2 ≤ (missing X k F x).card) :
    ∃ h, 2 ≤ h ∧ h < k ∧ SmallInter (outside F x) h ∧ lowerQ X.card k h ≤ (outside F x).card := by
  have h : ¬ SmallInter (outside F x) 1 := fun hi =>
    (show 1 < (missing X k F x).card from hm).not_ge
      ((linear_outside_bound hk hn hx hu hf hi).2 hc.ge)
  unfold SmallInter at h
  push Not at h
  obtain ⟨A,T,ha,ht,ne,h⟩ := h
  obtain ⟨i,hi,hi',hs,U,hU,W,hW,hne,he⟩ := max_intersection (outside_sub hu)
    ⟨A,ha,T,ht,ne,show 2 ≤ (A ∩ T).card from h⟩
  refine ⟨i,hi,hi',hs,?_⟩
  rw [lowerQ_eq _ _ (by omega),outside_eq (by omega) hx hu hc]
  exact Nat.add_le_add_right (weight_le_missing hn hx hu hf hU hW hne he (by omega)) _

lemma lowerQ_pos (hk : 1 ≤ k) (hn : 2*k+1 ≤ n) (h : ℕ) : 1 ≤ lowerQ n k h :=
  (Nat.div_pos (show k ≤ n-1 by omega) hk).trans_le (Nat.le_add_left ..)

theorem base_sound (hk : 3 ≤ k) (hn : 2*k+2 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (test : baseRow k X.card = true) : Centre X k := by
  intro F hu hf hc
  obtain ⟨x,hx,hmax⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  by_contra! hm
  obtain ⟨h,hl,hh,hs,hq⟩ := peak hk (by omega) hx hu hf hc hm
  simp only [baseRow,Bool.and_eq_true,decide_eq_true_eq] at test
  have g := scan_ok test.2 (show h-2 < k-2 by omega)
  rw [Nat.sub_add_cancel hl] at g
  have cap' := outside_cap hk (by omega) hi hu hf hc hx hmax test.1
  have hp := lowerQ_pos (show 1 ≤ k by omega) (show 2*k+1 ≤ X.card by omega) h
  simp only [baseCheck,Bool.or_eq_true,decide_eq_true_eq,term_fails_iff] at g
  rcases g with (g|g)|g
  · exact g.not_ge (hq.trans cap')
  · exact g.not_ge (avg_test hu hx hs hq hp le_rfl)
  · exact g (one_term (by omega) (by omega) hx hu hf hc hs hh (by omega) le_rfl le_rfl hq hp)

def baseBand (k : ℕ) := scan (fun i => baseRow k (2*k+2+i)) k

lemma upper_base (hk : 6 ≤ k) (hn : 2*k+1 ≤ X.card) (hn' : X.card ≤ 3*k+1)
    (test : baseBand k = true) : Upper X k := by
  apply upper_induction _ (by omega) hn
  intro Y hs hy hi
  have hv := card_le_card hs
  rcases hy.eq_or_lt with e|e
  · exact first_size hk e.symm
  have t := scan_ok test (show Y.card-(2*k+2) < k by omega)
  rw [Nat.add_sub_of_le (by omega : 2*k+2 ≤ Y.card)] at t
  exact base_sound (by omega) e (erasure_upper e hi) t

end Furedi.Small
