module

public import Erdos643Exact.GroupNumbers

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A local criterion when the exceptional set is empty. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {v t a q : ℕ}

lemma degree_control (hk : 10 ≤ k) (hn : 3*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (hs : SmallInter (outside F x) h) (hh : h+t < k) (ht : t ≤ 2)
    (ha : 2000*(X.card-2*k+1) + (k-3+t)*(k-1)*a ≤ a*(X.card-2*k+1)) :
    1000 * scaledDegree (outside F x) k 3 t * (X.card-2*k+1)^2 ≤
      a * (k-1)^2 * (missing X k F x).card := by
  let d := ((X.card-2*k:ℕ):ℝ)+1
  let p := ((k-1:ℕ):ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hg : 2000*d + ((k-3+t:ℕ):ℝ)*p*a ≤ a*d := by
    unfold p d
    exact_mod_cast ha
  have e : 2 + ((k-3+t:ℕ):ℝ)*(p/d)*((a:ℝ)/1000) ≤ a/1000 := by
    field_simp
    linarith only [hg]
  have h₀ := scaled_geometric hn hx hu hf hs hh ht (by positivity) (by positivity)
    (le_of_eq (div_mul_cancel₀ p hd.ne').symm) e le_rfl (show 3 ≤ k by omega)
  norm_num only [show 3-1=2 by decide] at h₀
  field_simp at h₀
  have h' : 1000 * (scaledDegree (outside F x) k 3 t : ℝ) * d^2 ≤
      a * p^2 * (missing X k F x).card := by linarith only [h₀]
  unfold d p at h'
  exact_mod_cast h'

theorem group_test (hk : 10 ≤ k) (hn : 3*k+2 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (he : exceptional X k F x = ∅) (ht : t ≤ 2) (hq : q ≤ 999)
    (test : LocalTest v (k-1) ((k-3+t)*(k-1)) ((k-3+t).choose t) a q)
    (hv : v ≤ X.card-1)
    (hh : ∀ h, k ≤ 2*h → h < k → SmallInter (outside F x) h →
      (∃ A ∈ outside F x, ∃ B ∈ outside F x, A ≠ B ∧ (A ∩ B).card = h) →
      weight (X.card-2*k) h ≤ (missing X k F x).card → h+t < k) :
    (missing X k F x).card ≤ 1 := by
  by_contra! hm
  obtain ⟨A,ha,B,hb,ne,hl⟩ := half_intersection hk hn hx hu hf hc hm
  obtain ⟨h,hg,hk',hs,hp⟩ := max_intersection (outside_sub hu) ⟨A,ha,B,hb,ne,le_rfl⟩
  obtain ⟨U,hU,W,hW,hn',he'⟩ := hp
  have hw := weight_le_missing (by omega) hx hu hf hU hW hn' he' (by omega)
  have th := hh h (by omega) hk' hs ⟨U,hU,W,hW,hn',he'⟩ hw
  have tt := test.mono hv
  have hd : X.card-1-2*(k-1) = X.card-2*k+1 := by omega
  have ha := tt.growth
  rw [hd] at ha
  have ds := tt.space
  rw [hd] at ds
  have dg := degree_control hk hn hx hu hf hs th ht ha
  have h₀ := (weight5 ds).trans ((weight_mono _ (show 5 ≤ h by omega)).trans hw)
  obtain ⟨e,hl',he'⟩ := no_exception (by omega) (by omega) hx hu hf hc he
  apply group_contra tt (by omega) (Nat.choose_pos (by omega)) (Nat.zero_lt_of_lt hm)
    hq (b := maxThrough (outside F x) 3) (e := e)
  · rw [hd]; exact dg
  · rw [hd]; exact h₀
  · exact hl'
  · rw [hd]; exact he'

end Furedi.Small
