module

public import Erdos643Exact.ShortLoss

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Use a two-point cover of the good link when there is one. Otherwise
branch one more time in the link. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local
variable {a b c : V} {d : ℕ}

lemma link_three (hk : 2 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (h : ∃ A ∈ good F x a, b ∉ A ∧ c ∉ A) :
    deg ((good F x a).filter (b ∈ ·)) c ≤ (k-1)*maxThrough (outside F x) 4 := by
  obtain ⟨A,ha,hb,he⟩ := h
  have e : (A.erase a).card = k-1 := by
    obtain ⟨fa,aa,_⟩ := mem_good.mp ha
    rw [card_erase_of_mem aa,(mem_powersetCard.mp (outside_sub hu fa)).2]
  rw [← e]
  apply Columns.meet_bound
  · intro T ht
    obtain ⟨g,hg⟩ := good_meet hk hn hx hu hf ha (mem_filter.mp (mem_filter.mp ht).1).1
    exact ⟨g,mem_inter.mpr ⟨(mem_inter.mp hg).1,mem_of_mem_erase (mem_inter.mp hg).2⟩⟩
  intro g hg
  have ga := (mem_erase.mp hg).1
  have gb : g ≠ b := fun h => hb (h ▸ mem_of_mem_erase hg)
  have gc : g ≠ c := fun h => he (h ▸ mem_of_mem_erase hg)
  apply le_trans _ (through_le (outside F x) (show ({g,a,b,c}:Finset V).card = 4 by
    simp [ga,gb,gc,ab,ac,bc]))
  apply card_le_card
  intro T ht
  obtain ⟨ht,gt⟩ := mem_filter.mp ht
  obtain ⟨ht,ct⟩ := mem_filter.mp ht
  obtain ⟨ht,bt⟩ := mem_filter.mp ht
  obtain ⟨ft,at',_⟩ := mem_good.mp ht
  exact mem_through.mpr ⟨ft,by simp [insert_subset_iff,gt,ct,at',bt]⟩

lemma link_cover (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (h₁ : 2*(k-1)*maxThrough (outside F x) 3 ≤ d)
    (h₂ : (k-1)^3*maxThrough (outside F x) 4 ≤ d)
    (hg : d < (good F x a).card) :
    ∃ b ∈ X.erase x, a ≠ b ∧ (good F x a).card ≤ (through (outside F x) {a,b}).card := by
  let H := good F x a
  obtain ⟨A,ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hg)
  obtain ⟨fa,aa,_⟩ := mem_good.mp ha
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (outside_sub hu fa)
  by_contra! h
  have g : ∀ b, a ≠ b → deg H b ≤ (k-1)*maxThrough (outside F x) 3 := by
    intro b ab
    have e : ∃ B ∈ H, b ∉ B := by
      by_contra! ht
      apply (h b (sa (ht A ha)) ab).not_ge
      apply card_le_card
      intro B hB
      obtain ⟨fb,ab',_⟩ := mem_good.mp hB
      exact mem_through.mpr ⟨fb,insert_subset ab' (singleton_subset_iff.mpr (ht B hB))⟩
    obtain ⟨B,hB,bB⟩ := e
    exact link_at (by omega) hn hx hu hf ab hB bB
  have e : ∀ b c, a ≠ b → a ≠ c → ∃ T ∈ H, b ∉ T ∧ c ∉ T := by
    intro b c ab ac
    by_contra! ht
    have s : H ⊆ H.filter (b ∈ ·) ∪ H.filter (c ∈ ·) := by
      intro T hT
      by_cases bt : b ∈ T
      · exact mem_union_left _ (mem_filter.mpr ⟨hT,bt⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hT,ht T hT bt⟩)
    have h' := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add (g b ab) (g c ac)))
    rw [← two_mul,← mul_assoc] at h'
    exact hg.not_ge (h'.trans h₁)
  have q : ∀ b, a ≠ b → deg H b ≤ (k-1)^2*maxThrough (outside F x) 4 := by
    intro b ab
    obtain ⟨B,hB,bB,_⟩ := e b b ab ab
    obtain ⟨fb,ba,_⟩ := mem_good.mp hB
    have cb : (B.erase a).card = k-1 := by
      rw [card_erase_of_mem ba,(mem_powersetCard.mp (outside_sub hu fb)).2]
    rw [sq,Nat.mul_assoc,← cb]
    apply Columns.meet_bound
    · intro T ht
      obtain ⟨g,hg⟩ := good_meet (by omega) hn hx hu hf hB (mem_filter.mp ht).1
      exact ⟨g,mem_inter.mpr ⟨(mem_inter.mp hg).1,mem_of_mem_erase (mem_inter.mp hg).2⟩⟩
    intro c hc
    have ac := (mem_erase.mp hc).1.symm
    have bc : b ≠ c := by rintro rfl; exact bB (mem_of_mem_erase hc)
    rw [cb]
    exact link_three (by omega) hn hx hu hf ab ac bc (e b c ab ac)
  apply hg.not_ge
  apply le_trans _ h₂
  rw [pow_succ',Nat.mul_assoc]
  conv_rhs => lhs; rw [← ca,← card_erase_of_mem aa]
  apply Columns.meet_bound
  · intro T ht
    obtain ⟨c,hc⟩ := good_meet (by omega) hn hx hu hf ha ht
    exact ⟨c,mem_inter.mpr ⟨(mem_inter.mp hc).1,mem_of_mem_erase (mem_inter.mp hc).2⟩⟩
  intro b hb
  exact q b (mem_erase.mp hb).1.symm

end Furedi.Small
