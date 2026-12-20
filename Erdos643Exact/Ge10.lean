module

public import Erdos643Exact.JointBound

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Completion of the induction for ranks at least ten. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

theorem tail_degree (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    ∃ x ∈ X, 0.8*S X.card k < degree F x := by
  obtain ⟨_,h,_⟩ := tail_space hk ht hn
  by_contra! hmax
  have hl : ∀ x ∈ X, degree F x ≤ 0.24*S X.card k := by
    intro x hx
    exact ((degree_gap hk ht hn hu hf hc hi hx).resolve_right (hmax x hx).not_gt).le
  let s := (X.card.choose (k-2) : ℝ) / X.card
  have hn₀ : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hn₀
  have he : (X.card:ℝ)*s = X.card.choose (k-2) := by unfold s; field_simp
  have h₁ := marked_lower hk ht hn hu hf hc hi hl hs he
  have h₂ := marked_upper (by omega) hf (mul_pos (Nat.cast_pos.mpr (by omega)) hs)
    (joint_bound hk ht hn hf hs he)
  rw [← he] at h₂
  linarith only [h₂,pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0)]

theorem tail_centre (hk : 10 ≤ k) (ht : k < 32) (hn : limit k < X.card)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k) :
    Centre X k := by
  intro F hu hf hc
  obtain ⟨hl,h,_⟩ := tail_space hk ht hn
  obtain ⟨x,hx,hd⟩ := tail_degree hk ht hn hu hf hc hi
  have h₁ : longEnd k < X.card := by unfold longEnd; omega
  have e := degree_outside F x
  rw [outside_eq (by omega) hx hu hc,hc,bound,Nat.cast_add,Nat.cast_add,← S] at e
  have hm : 5*((missing X k F x).card:ℝ) ≤ S X.card k := by linarith only [e,hd]
  have hg : 5*(missing X k F x).card ≤ (X.card-1).choose (k-1) := by
    unfold S at hm
    exact_mod_cast hm
  have he := high_empty hk h₁ hx hu hf hc hi (Or.inr ⟨hg,by omega⟩)
  exact ⟨x,hx,local_long hk ht (by omega) hx hu hf hc he (by omega)⟩

end Furedi.Small

open Finset
namespace Furedi
open Furedi.Small
variable {V : Type*} [DecidableEq V] {X : Finset V} {k : ℕ}

theorem upper_ge_10 (hk : 10 ≤ k) (hn : 2*k+1 ≤ X.card) : Upper X k := by
  rcases lt_or_ge k 32 with ht|ht
  · apply upper_induction _ (by omega) hn
    intro Y _ hy hi
    rcases le_or_gt Y.card (longEnd k) with h|h
    · exact centre_middle hk ht hy h hi
    rcases le_or_gt Y.card (limit k) with e|e
    · exact continue_centre hk ht h e hi
    exact tail_centre hk ht e hi
  exact upper_ge_32 ht hn

open scoped Classical in
theorem formula_ge_10 (hk : 10 ≤ k) (hn : 2*k+1 ≤ X.card) :
    ((X.powersetCard k).powerset.filter Admissible).sup card = bound X.card k :=
  (sup_eq_iff_upper (by omega) (by omega) (fun _ _ => Iff.rfl)).mpr (upper_ge_10 hk hn)

#print axioms formula_ge_10
end Furedi
