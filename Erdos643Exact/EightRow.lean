module

public import Erdos643Exact.EightNear

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Interval tests in rank eight from n=26 to 110. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {a b u : ℕ}

def eightMid (a b u : ℕ) :=
  decide (26 ≤ a) && decide (2 ≤ u) && decide (u ≤ 4) &&
  rCheck 8 a b && wCheck 8 a b u && (decide (82 ≤ a) || decide (4 ≤ u) ||
    (termFails 8 4 (a-16) (b-1) (lowerQ a 8 4) 2 &&
      (decide (3 ≤ u) || (exceeds 8 5 (a-16) (b-1) (lowerQ a 8 5) 2 40 &&
        exceeds 8 5 (a-16) (b-1) (lowerQ a 8 5) 3 60))))

lemma eight_row (hl : a ≤ X.card) (hr : X.card ≤ b)
    (hi : ∀ i ∈ X, Upper (X.erase i) 8) (test : eightMid a b u = true) :
    Centre X 8 := by
  intro F hu hf hc
  simp only [eightMid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,term_fails_iff] at test
  obtain ⟨⟨⟨⟨⟨ha,h₂⟩,h₄⟩,r⟩,w⟩,t⟩ := test
  obtain ⟨x,hx,hmax⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  have hm := missing_lt (by decide : 3 ≤ 8) (by omega) hl hr (by omega : u < 8)
    hi hu hf hc hx hmax r w
  rcases t with (t|t)|⟨g,p⟩
  · have h₆ : (missing X 8 F x).card < weight (X.card-16) 6 :=
      hm.trans_le (weight_mono _ (by omega))
    by_contra! hm'
    obtain ⟨h,hh,_,hs,hw⟩ := small_large (by decide : 5 ≤ 8) (by decide) (by omega) hx hu hf hc hm'
    have gh : h < 6 := lt_of_not_ge fun e => h₆.not_ge ((weight_mono _ e).trans hw)
    exact cut85.sound (by omega) hx hu hf hc (no_heavy_one (by decide) (by omega) h₆)
      (fun _ _ a b e => (hs a b e).trans (by omega)) ((weight_mono _ (by omega)).trans hw)
  · by_contra! hm'
    obtain ⟨h,hh,_,_,hw⟩ := small_large (by decide : 5 ≤ 8) (by decide) (by omega) hx hu hf hc hm'
    exact hm.not_ge ((weight_mono _ (by omega)).trans hw)
  by_contra! hm'
  obtain ⟨h,hh,_,hs,hw⟩ := small_large (by decide : 5 ≤ 8) (by decide) (by omega) hx hu hf hc hm'
  have gh : h < 8-u := lt_of_not_ge fun e => hm.not_ge ((weight_mono _ e).trans hw)
  rcases le_or_gt h 4 with h₅|h₆
  · have hs' : SmallInter (outside F x) 4 := fun _ _ a b e => (hs a b e).trans h₅
    exact g (one_term (by decide) (by omega) hx hu hf hc hs' (by decide) (by decide)
      (by omega) (by omega) (lowerQ_le (by decide) hx hu hc hl (by decide) (by omega) hw)
      (lowerQ_pos (by decide) (by omega) _))
  rcases p with p|⟨p,q⟩
  · omega
  have hs' : SmallInter (outside F x) 5 := fun _ _ a b e => (hs a b e).trans (by omega)
  exact two_terms (by decide) (by omega) hx hu hf hc hs' (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
    (lowerQ_le (by decide) hx hu hc hl (by decide) (by omega) hw)
    (lowerQ_pos (by decide) (by omega) _) p q

end Furedi.Small
