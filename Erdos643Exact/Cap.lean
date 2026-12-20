module

public import Erdos643Exact.OneTerm

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A computable upper bound on the number of outside edges, using erasures
and the union count. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

def den (n k : ℕ) := fastChoose (n-1-k) (k-1)
def gap (n k : ℕ) := den n k - fastChoose (n-k-3) (n-2*k)
def initial (n k : ℕ) := 2 * fastChoose n (2*k) / gap n k + (n-1)

lemma gap_eq (hk : 3 ≤ k) (hn : 2*k+1 ≤ n) : (gap n k : ℝ) = G n k := by
  have h := G_pos hk hn
  unfold G D at *
  rw [gap,den,fastChoose_eq,fastChoose_eq,Nat.cast_sub]
  exact Nat.cast_le (α := ℝ) |>.mp (sub_pos.mp h).le

lemma initial_le (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X)
    (hmax : MaxDegree F X x) : (outside F x).card ≤ initial X.card k := by
  have h := max_outside hk hn hi hu hf hc hx hmax
  have hg : 0 < gap X.card k := by
    exact Nat.cast_pos (α := ℝ) |>.mp (by rw [gap_eq hk hn]; exact G_pos hk hn)
  rw [initial,fastChoose_eq,add_comm]
  rcases le_or_gt (outside F x).card (X.card-1) with he|he
  · exact he.trans (Nat.le_add_right ..)
  rw [← Nat.sub_le_iff_le_add',Nat.le_div_iff_mul_le hg]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,gap_eq hk hn,Nat.cast_sub he.le,Nat.cast_sub (by omega : 1 ≤ X.card),
    Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,← le_div_iff₀ (G_pos hk hn)]
  linarith only [h]

def nextCap (n k Q : ℕ) :=
  fastChoose (n-1) (2*k-1) / (den n k + (n-1)/k - Q)

lemma tighten {Q : ℕ} (hk : 1 ≤ k) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hq : (outside F x).card ≤ Q) (hp : Q < den X.card k + (X.card-1)/k) :
    (outside F x).card ≤ nextCap X.card k Q := by
  rw [nextCap,fastChoose_eq,Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp),den,fastChoose_eq]
  apply le_trans _ (unions_through hk hx hu hf)
  have he := outside_eq hk hx hu hc
  exact Nat.mul_le_mul_left _ (by omega)

def CapOK (n k : ℕ) :=
  initial n k < den n k + (n-1)/k ∧ nextCap n k (initial n k) < den n k + (n-1)/k

def cap (n k : ℕ) := nextCap n k (nextCap n k (initial n k))

lemma outside_cap (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hi : ∀ i ∈ X, Upper (X.erase i) k) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (hc : F.card = bound X.card k) (hx : x ∈ X)
    (hmax : MaxDegree F X x) (h : CapOK X.card k) :
    (outside F x).card ≤ cap X.card k :=
  tighten (by omega) hx hu hf hc (tighten (by omega) hx hu hf hc
    (initial_le hk hn hi hu hf hc hx hmax) h.1) h.2

end Furedi.Small
