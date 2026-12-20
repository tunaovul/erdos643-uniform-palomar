module

public import Erdos643Exact.Ge32

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Starting the degree induction one point earlier than the statement. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

theorem upper_double (hk : 1 ≤ k) (hn : X.card = 2*k) : Upper X k := by
  intro F hu hf
  let G := F.image (X \ ·)
  have e : ∀ A ∈ F, X \ (X \ A) = A := by
    intro A ha
    have sa := (mem_powersetCard.mp (hu ha)).1
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => by tauto,fun ia => ⟨sa ia,fun h => h.2 ia⟩⟩
  have cg : G.card = F.card := by
    apply card_image_of_injOn
    intro A ha B hb eq
    exact (e A ha).symm.trans ((congrArg (X \ ·) eq).trans (e B hb))
  have ug : G ⊆ X.powersetCard k := by
    intro B hb
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hu ha)
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sa]; omega⟩
  have ci : (F ∩ G).card ≤ 2 := by
    apply le_trans _ (hf.count_splits X)
    apply card_le_card
    intro A ha
    obtain ⟨ha,ga⟩ := mem_inter.mp ha
    refine mem_filter.mpr ⟨ha,(mem_powersetCard.mp (hu ha)).1,?_⟩
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ga
    rwa [e B hb]
  have c := card_le_card (union_subset hu ug)
  rw [card_powersetCard,hn] at c
  have j := J_twice hk
  unfold J N at j
  have j' : 2*(2*k-1).choose k = (2*k).choose k := by exact_mod_cast j
  have j'' : (2*k-1).choose k = (2*k-1).choose (k-1) := Nat.choose_symm_of_eq_add (by omega)
  have d := Nat.div_pos (show k ≤ 2*k-1 by omega) hk
  rw [bound,hn]
  have := card_union_add_card_inter F G
  omega

lemma first_N (hk : 6 ≤ k) : 16*(k:ℝ)*(2*k+1) ≤ N (2*k+1) k := by
  have hl : 8*(k:ℝ)*(k+1) ≤ J k := by
    induction k,hk using Nat.le_induction with
    | base => norm_num [J,Nat.choose_eq_factorial_div_factorial]
    | succ k hk ih =>
      have h : (6:ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_add,Nat.cast_one]
      nlinarith [J_growth (show 1 ≤ k by omega)]
  have e := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k=k+1 by omega] at e
  have e' : N (2*k) k * (2*k+1:ℝ) = N (2*k+1) k * (k+1:ℝ) := by
    unfold N
    exact_mod_cast e
  rw [← J_twice (by omega)] at e'
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < k+1 by positivity)
  linarith only [e',mul_le_mul_of_nonneg_right hl (show 0 ≤ (2*k+1:ℝ) by positivity)]

end Furedi.Small
