module

public import Erdos643Exact.LinearMeeting

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting pairs whose intersection has size at most r. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

def narrow (H : Finset (Finset V)) (r : ℕ) :=
  H.offDiag.filter fun p => (p.1 ∩ p.2).card ≤ r

@[simp] lemma mem_narrow {p : Finset V × Finset V} :
    p ∈ narrow H r ↔ p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≤ r := by
  simp only [narrow,mem_filter,mem_offDiag,and_assoc]

lemma narrow_count (H : Finset (Finset V)) (r : ℕ) (U : Finset (Finset V))
    (f : Finset V → Finset V → Prop) [∀ A W, Decidable (f A W)] :
    (∑ p ∈ narrow H r, (U.filter (fun W => f p.1 W ∧ f p.2 W)).card) =
      ∑ W ∈ U, (narrow (H.filter (fun A => f A W)) r).card := by
  simp_rw [card_eq_sum_ones (s := U.filter _),sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun W _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext p
  simp only [mem_filter,mem_narrow]
  tauto

lemma narrow_offDiag (H : Finset (Finset V)) (r : ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ narrow H r, f (p.1 ∩ p.2).card) =
      Furedi.offDiag H (fun A B => if (A ∩ B).card ≤ r then f (A ∩ B).card else 0) := by
  have eq : narrow H r = (H ×ˢ H).filter fun p =>
      p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≤ r := by
    ext; simp only [mem_narrow,mem_filter,mem_product,and_assoc]
  rw [eq,sum_filter,sum_product]
  refine sum_congr rfl fun A ha => ?_
  rw [← filter_ne']
  rw [sum_filter]
  exact sum_congr rfl fun B _ => by simp [ite_and,ne_comm]

lemma narrow_erase (H : Finset (Finset V)) (r : ℕ) (p : Finset V → Prop)
    [DecidablePred p] (h : (H.filter p).card ≤ 1) :
    (narrow H r).card ≤ 2*(H.card-1)+(narrow (H.filter fun A => ¬ p A) r).card := by
  rcases (H.filter p).eq_empty_or_nonempty with e|⟨A,ha⟩
  · have g : H.filter (fun A => ¬ p A) = H := by
      apply filter_true_of_mem
      exact fun a h₁ h₂ => by simpa [e] using (show a ∈ H.filter p from mem_filter.mpr ⟨h₁,h₂⟩)
    rw [g]
    exact Nat.le_add_left ..
  have h' (B : Finset V) (hb : B ∈ H) (ne : B ≠ A) : ¬ p B :=
    fun hp => ne (card_le_one.mp h B (mem_filter.mpr ⟨hb,hp⟩) A ha)
  have g : narrow H r ⊆ ({A} ×ˢ H.erase A ∪ H.erase A ×ˢ {A}) ∪
      narrow (H.filter fun B => ¬ p B) r := by
    intro t ht
    obtain ⟨u,v,ne,l⟩ := mem_narrow.mp ht
    by_cases e : t.1 = A
    · exact mem_union_left _ (mem_union_left _ (mk_mem_product (mem_singleton.mpr e)
        (mem_erase.mpr ⟨by rw [← e]; exact ne.symm,v⟩)))
    by_cases f : t.2 = A
    · exact mem_union_left _ (mem_union_right _ (mk_mem_product (mem_erase.mpr ⟨e,u⟩)
        (mem_singleton.mpr f)))
    exact mem_union_right _ (mem_narrow.mpr ⟨mem_filter.mpr ⟨u,h' _ u e⟩,
      mem_filter.mpr ⟨v,h' _ v f⟩,ne,l⟩)
  apply (card_le_card g).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_right
  apply (card_union_le ..).trans
  rw [card_product,card_product,card_singleton,one_mul,mul_one,card_erase_of_mem (mem_filter.mp ha).1,two_mul]

end Furedi.Small
