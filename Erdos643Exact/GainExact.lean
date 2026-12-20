module

public import Erdos643Exact.SixHigh

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A continuous lower bound for the extension loss. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s z : ℝ}

variable {m w : ℕ} {t u b : ℝ}

def price (k : ℕ) (t : ℝ) := (1/(k:ℝ))/t+(1-t)^(k-1)

lemma price_le (hk : 1 ≤ k) (hn : 0 < n) (hw : w ≤ n)
    (ht : t = (w:ℝ)/n) (hp : 0 < t)
    (hm : (w+1)*m+(n-w).choose k ≤ (n+1).choose k) :
    (m:ℝ) + ((n-w).choose (k-1):ℝ) ≤ price k t*(n.choose (k-1):ℝ) := by
  have h := (Nat.cast_pos (α := ℝ)).mpr hn
  have hh := (Nat.cast_pos (α := ℝ)).mpr (show 0 < k by omega)
  have he : t*(n:ℝ) = w := by rw [ht,div_mul_cancel₀ _ h.ne']
  have ht' : t ≤ 1 := by rw [ht,div_le_one h]; exact_mod_cast hw
  unfold price
  rw [add_mul]
  apply add_le_add
  · have en := Nat.add_one_mul_choose_eq n (k-1)
    rw [Nat.sub_add_cancel hk] at en
    have g : ((w:ℝ)+1)*m*k ≤ ((n:ℝ)+1)*n.choose (k-1) := by
      exact_mod_cast (Nat.mul_le_mul_right k (Nat.le_of_add_right_le hm)).trans_eq
        en.symm
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,div_mul_eq_mul_div,le_div_iff₀ hh]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
    linarith only [g,congrArg (fun x : ℝ => x*m*k) he,
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ (m:ℝ)*k by positivity)]
  exact binom_upper hw hn (a := 1-t) (by linarith only [he]) le_rfl

lemma gain_exact (hk : 4 ≤ k) (hn : 2*k+1 ≤ X.card)
    (hu : F ⊆ X.powersetCard k) (hf : Admissible F) (hc : F.card = bound X.card k)
    (hi : ∀ Z ⊆ X, 2*k+1 ≤ Z.card → Z.card < X.card → Upper Z k)
    (hT : T ∈ X.powersetCard (k-1))
    (ht : t = ((through F T).card:ℝ) / ((X.card-(k-1):ℕ):ℝ)) (hp : 0 < t)
    (hb : ((X.card-(k-1)).choose (k-1):ℝ) ≤ b*S X.card k)
    (he : pointSum (degree F) T ≤ (z+(1-u))*S X.card k) :
    u-b*price k t ≤ z := by
  obtain ⟨m,hm,g⟩ := loss_exact hk hu hf hT hi
  have hw : (through F T).card ≤ X.card-(k-1) := by
    rw [← ext_card (by omega) hu hT]
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_sdiff_of_subset (mem_powersetCard.mp hT).1,(mem_powersetCard.mp hT).2]
  have le : t ≤ 1 := by
    rw [ht,div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hw
  have h₁ := price_le (by omega) (by omega) hw ht hp hm
  have h₂ : S X.card k ≤ F.card := by rw [hc,bound,Nat.cast_add,S]; simp
  apply le_of_mul_le_mul_right _ (S_pos (show k ≤ X.card by omega))
  linarith only [g,h₁,h₂,he,mul_le_mul_of_nonneg_left hb (show 0 ≤ price k t by
    have := sub_nonneg.mpr le
    unfold price; positivity)]

end Furedi.Small
