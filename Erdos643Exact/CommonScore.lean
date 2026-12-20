module

public import Erdos643Exact.IsolatedScore

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Combine the three possible shapes of covers for a common link. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

namespace Weighted
variable {W : V → V → ℝ} {a t : ℝ}

variable {M : ℕ} {Y : ℝ}

lemma adjacent_score (hk : 4 ≤ k) (hs : Valid X k F W a t)
    (hi : Meeting (common X k F y z))
    (lim : ∀ T : Finset V, T.card = 3 → (through (common X k F y z) T).card ≤ M)
    (hc : Cover (common X k F y z) i j)
    (hd : Cover (common X k F y z) i l) (hne : l ≠ j)
    (ht : max 1 (6/t^2) ≤ Y)
    (he : 1+2*((k-1:ℕ):ℝ)*(k-2:ℕ)*M/(t*a) ≤ Y) :
    ∑ w ∈ X, joint X k F W w y z ≤ Y := by
  by_cases ha : Cover (common X k F y z) j l
  · exact (triangle_joint hk hs hc hd ha).trans ht
  exact (side_score hk hs hc hd hne.symm
    (cover_trim (filter_subset ..) hi lim hc hd hne.symm ha)).trans he

lemma common_score (hk : 4 ≤ k) (hs : Valid X k F W a t)
    (hf : Admissible F) (hne : y ≠ z)
    (lim : ∀ T : Finset V, T.card = 3 → (through (common X k F y z) T).card ≤ M)
    (ht : max 1 (6/t^2) ≤ Y)
    (he : 1+2*((k-1:ℕ):ℝ)*(k-2:ℕ)*M/(t*a) ≤ Y)
    (hiso : 4*(((k-2)^2*M:ℕ):ℝ)/(t*a)+4*(((k-2)^2*M:ℕ):ℝ)^2/a^2 ≤ Y)
    (hn : Meeting (common X k F y z) → (∀ i j, ¬ Cover (common X k F y z) i j) →
      ((common X k F y z).card:ℝ)^2 ≤ Y*a^2) :
    ∑ w ∈ X, joint X k F W w y z ≤ Y := by
  let H := common X k F y z
  have hu : H ⊆ X.powersetCard (k-1) := filter_subset ..
  have hi : Meeting H := fun _ a _ b => common_inter hk hf hne a b
  by_cases h : ∀ i j, ¬ Cover H i j
  · have g : ∀ w ∈ X, records H w ⊆ H ×ˢ H := fun _ _ => filter_subset ..
    apply (joint_sum_bound hk hs (Subset.refl _) g).trans
    rw [card_product,Nat.cast_mul,← sq,div_le_iff₀ (pow_pos hs.ha _)]
    exact hn hi h
  push Not at h
  obtain ⟨i,j,hc⟩ := h
  by_cases aa : ∀ l, l ≠ i → ¬ Cover H j l
  · by_cases bb : ∀ l, l ≠ j → ¬ Cover H i l
    · have ij : i ≠ j := by
        rintro rfl
        have h : ∀ l, Cover H i l := fun _ A ha => Or.inl ((hc A ha).elim id id)
        by_cases e : y = i
        · exact aa z (by rintro rfl; exact hne e) (h z)
        exact aa y e (h y)
      exact (isolated_score hk hs ij hc (isolated_trim hu hi lim hc aa)
        (isolated_trim hu hi lim (cover_swap hc) bb)).trans hiso
    push Not at bb
    obtain ⟨l,ne,hd⟩ := bb
    exact adjacent_score hk hs hi lim hc hd ne ht he
  push Not at aa
  obtain ⟨l,ne,hd⟩ := aa
  exact adjacent_score hk hs hi lim (cover_swap hc) hd ne ht he

end Weighted
end Furedi.Small
