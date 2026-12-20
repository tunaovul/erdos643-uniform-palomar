module

public import Erdos643Exact.LocalCut

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Short endpoint checks in ranks five through eight. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local

theorem cut85 : Cut 8 81 2 4 5 3800000 := by unfold Cut; decide +kernel
theorem cut86 : Cut 8 110 1 4 6 3100000 := by unfold Cut; decide +kernel
theorem cut74 : Cut 7 62 2 4 4 4460000 := by unfold Cut; decide +kernel
theorem cut75 : Cut 7 85 1 4 5 3580000 := by unfold Cut; decide +kernel
theorem cut64 : Cut 6 64 1 4 4 4200000 := by unfold Cut; decide +kernel
theorem cut63 : Cut 6 70 2 3 3 3950000 := by unfold Cut; decide +kernel
theorem cut53 : Cut 5 70 1 3 3 3820000 := by unfold Cut; decide +kernel

lemma inter_limit (hk : 3 ≤ k) (hn : 2*k+1 ≤ X.card) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F)
    (he : exceptional X k F x = ∅) : SmallInter (outside F x) (k-2) := by
  intro A B ha hb ne
  by_contra! hi
  have ca := (mem_powersetCard.mp (outside_sub hu ha)).2
  have cb := (mem_powersetCard.mp (outside_sub hu hb)).2
  have ce : (A ∩ B).card = k-1 := by
    by_contra! hn'
    exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have hm : ∀ T ∈ heavy X k F x (k-1), False := by
    intro T ht
    obtain ⟨st,ct⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    rw [show k-(k-1)=1 by omega] at ct
    obtain ⟨i,rfl⟩ := card_eq_one.mp ct
    have e : i ∈ exceptional X k F x := mem_filter.mpr ⟨st (mem_singleton_self i),ht⟩
    simp [he] at e
  exact (heavy_diff hn hx hu hf ha hb ne ce (by omega)).elim (hm _) (hm _)

theorem local_finish (hk : 5 ≤ k) (ht : k ≤ 8) (hx : x ∈ X)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (he : exceptional X k F x = ∅)
    (hv : (if k = 8 then 110 else if k = 7 then 85 else 70) ≤ X.card-1) :
    (missing X k F x).card ≤ 1 := by
  have hn : 3*k+2 ≤ X.card := by split_ifs at hv <;> omega
  by_contra! hm
  obtain ⟨h,hh,hl,hs,hw⟩ := small_large hk (by omega) hn hx hu hf hc hm
  have g := inter_limit (by omega) (by omega) hx hu hf he
  interval_cases k
  · exact cut53.sound hv hx hu hf hc he g ((weight_mono _ (by omega)).trans hw)
  · rcases le_or_gt h 3 with h₃|h₃
    · exact cut63.sound hv hx hu hf hc he (fun _ _ a b n => (hs a b n).trans h₃)
        ((weight_mono _ (by omega)).trans hw)
    · exact cut64.sound (by simp at hv; omega) hx hu hf hc he g ((weight_mono _ h₃).trans hw)
  · exact cut75.sound hv hx hu hf hc he g ((weight_mono _ (by omega)).trans hw)
  · exact cut86.sound hv hx hu hf hc he g ((weight_mono _ (by omega)).trans hw)

end Furedi.Small
