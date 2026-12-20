module

public import Erdos643Exact.GroupTest

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Both endpoint tests at each rank, verified by kernel reduction. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

def shortEnd (k : ℕ) := 17*k^2/10
def longEnd (k : ℕ) := 35*k^2/10

def multiplier (k v t : ℕ) :=
  let d := v-2*(k-1)
  2000*d/(d-(k-3+t)*(k-1))+1

def endpoint (k v t q : ℕ) : Bool :=
  let p := k-1
  let d := v-2*p
  let f := fastChoose (k-3+t) t
  let a := multiplier k v t
  decide (50 ≤ d) && decide (2000*d+(k-3+t)*p*a ≤ a*d) &&
    decide (8000000*v ≤ q^2*d^2) && decide (v*p*(10*f+a*p^2) ≤ (999-q)*f*d^2)

lemma endpoint_sound {v t q : ℕ} (h : endpoint k v t q = true) :
    LocalTest v (k-1) ((k-3+t)*(k-1)) ((k-3+t).choose t) (multiplier k v t) q := by
  simp only [endpoint,Bool.and_eq_true,decide_eq_true_eq,fastChoose_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

lemma endpoints (hk : 10 ≤ k) (ht : k < 32) :
    endpoint k (shortEnd k) 2 250 = true ∧ endpoint k (longEnd k) 1 170 = true := by
  interval_cases k <;> decide +kernel

theorem local_short (hk : 10 ≤ k) (ht : k < 32) (hn : 3*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (he : Local.exceptional X k F x = ∅) (hv : shortEnd k ≤ X.card-1)
    (hl : (missing X k F x).card < weight (X.card-2*k) (k-2)) :
    (missing X k F x).card ≤ 1 := by
  apply group_test hk hn hx hu hf hc he (by decide : 2 ≤ 2) (by decide : 250 ≤ 999)
    (endpoint_sound (endpoints hk ht).1) hv
  intro h _ _ _ _ hw
  by_contra! g
  exact hl.not_ge ((weight_mono _ (by omega)).trans hw)

theorem local_long (hk : 10 ≤ k) (ht : k < 32) (hn : 3*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (he : Local.exceptional X k F x = ∅) (hv : longEnd k ≤ X.card-1) :
    (missing X k F x).card ≤ 1 := by
  apply group_test hk hn hx hu hf hc he (by decide : 1 ≤ 2) (by decide : 170 ≤ 999)
    (endpoint_sound (endpoints hk ht).2) hv
  intro h _ hh _ hp _
  by_contra! g
  have e : h = k-1 := by omega
  subst h
  have hl : ∀ A ∈ outside F x, ∀ B ∈ outside F x, A ≠ B →
      (A ∩ B).card < k-1 := by
    intro A ha B hb ne
    by_contra! hi
    have ca := (mem_powersetCard.mp (outside_sub hu ha)).2
    have cb := (mem_powersetCard.mp (outside_sub hu hb)).2
    have ce : (A ∩ B).card = k-1 := by
      by_contra! hn'
      exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega)))
    have hm : ∀ T ∈ heavy X k F x (k-1), False := by
      intro T ht'
      obtain ⟨st,ct⟩ := mem_powersetCard.mp (mem_filter.mp ht').1
      rw [show k-(k-1)=1 by omega] at ct
      obtain ⟨i,rfl⟩ := card_eq_one.mp ct
      have e : i ∈ Local.exceptional X k F x := mem_filter.mpr ⟨st (mem_singleton_self i),ht'⟩
      simp [he] at e
    exact (heavy_diff (by omega) hx hu hf ha hb ne ce (by omega)).elim (hm _) (hm _)
  obtain ⟨A,ha,B,hb,ne,ce⟩ := hp
  exact (hl A ha B hb ne).ne ce

end Furedi.Small
