module

public import Erdos643Exact.FiveCaps

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Maximum outside intersection two through n=17. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

lemma five_two_arith {m q j g : ℕ} (hl : 14 ≤ n) (hr : n ≤ 17)
    (hm : n-10+1 ≤ m) (hq : q = m+(n-1)/5)
    (ha : (n-10+1)*j ≤ 4*(q*m)+2*(m*(m-1)))
    (hg : q*5 ≤ g+m) (he : g^2 ≤ (n-1)*(j+g)) : False := by
  have e : 4*m+10 ≤ g := by omega
  have f : m*(m-1)+m=m^2 := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ m),sq]
  subst q
  have h := Nat.mul_le_mul_left g e
  have h' := Nat.mul_le_mul_left m e
  have h'' := Nat.mul_le_mul_left m (show 5 ≤ m by omega)
  interval_cases n <;> norm_num at ha he <;>
    nlinarith only [h,h',h'',ha,he,e,f,show 5 ≤ m by omega]

lemma five_two (hl : 14 ≤ X.card) (hr : X.card ≤ 17)
    (hi : ∀ i ∈ X, Upper (X.erase i) 5) : Centre X 5 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have hs : SmallInter (outside F x) 2 := by
    rcases le_or_gt X.card 16 with h|h
    · exact iter_start (by decide) (by omega) hi hx hu hf hc hm (it5_14 hl h)
    exact iter_start (by decide) (by omega) hi hx hu hf hc hm (it5_17 h hr)
  by_contra! h
  have hg := distinct_good (by decide) hx hu (fun _ _ g h' ne => (hs g h' ne).trans (by decide))
  rw [sum_degrees (outside_sub hu)] at hg
  exact five_two_arith hl hr (missing_ge_two_weight (by decide) (by omega) hx hu hf hc h)
    (outside_eq (by decide) hx hu hc) (narrow_two (by omega) hx hu hf hs) hg
    (good_collision (by decide) (by omega) hx hu hf)

end Furedi.Small
