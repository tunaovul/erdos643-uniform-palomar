module

public import Erdos643Exact.GrandScore

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Column costs with a separate rate for each of the incidence counts. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

open Weighted
variable {f g : V → V → ℝ} {d c e m s : ℝ}

variable {a t r L J A R b : ℝ}

structure Rates where
  scale : ℝ
  half : ℝ
  base : ℝ
  linear : ℝ
  prod : ℝ
  centre : ℝ
  const : ℝ
  point : ℝ
  present : ℝ
  outer : ℝ
  extra : ℝ

variable {p : Rates}
def baseline (n : ℕ) := (bound n 4:ℝ)-bound (n-1) 4

def Rates.price (p : Rates) (n hi : ℕ) (w P Q : ℝ) :=
  p.const + p.point*w + p.present*P + p.outer*Q +
    p.extra*max 0 (P+Q-baseline n-hi)

def Rates.total (p : Rates) (n : ℕ) (d E : ℝ) :=
  let v := ((n-1:ℕ):ℝ)
  2*v*p.centre + v*((n-1-1:ℕ):ℝ)*p.const +
    p.point*(6*d)+p.present*((6*v-12)*d)+
    p.outer*((8*((n-1-1:ℕ):ℝ)-12)*(bound n 4-d))+p.extra*E

def Rates.valid (p : Rates) :=
  0 < p.scale ∧ 0 < p.half ∧ 0 < p.base ∧ 0 < p.linear ∧
    FourJoint p.base p.linear p.prod ∧ 0 ≤ p.extra

def Rates.test (p : Rates) (u e A R L : ℝ) :=
  Loss (2*u+1) ((2*u^2-2*u-1+(2*u+1)*e)*p.scale)
    ((2*u-1+e)*p.scale) A R p.half L

def Rates.fits (p : Rates) (w h L : ℝ) : Prop :=
  ∃ A R u, p.base*p.scale ≤ A ∧ p.linear*max w h*p.scale ≤ A ∧
    max w h*h*p.scale^2 ≤ p.prod*A^2 ∧ 0 ≤ u ∧
    ((max w h ≤ u ∧ p.test u 0 A R L) ∨
     (h ≤ u ∧ p.test u (4-2*w) A R (L-p.scale*w)))

lemma Rates.works (hv : p.valid) (hu : H ⊆ X.powersetCard 2)
    (hh : ∀ i, i ≠ x → degree H i ≤ d)
    (hp : 0 ≤ d) (he : p.fits (degree H x) d L) :
    Affordable H p.base p.linear p.prod p.scale p.half L := by
  obtain ⟨A,R,u,ha,ht,hp',hem,hg⟩ := he
  obtain ⟨hs,_,hb,hlin,hj,_⟩ := hv
  have hm (i : V) : degree H i ≤ max (degree H x) d := by
    by_cases e : i = x
    · rw [e]; exact le_max_left ..
    exact le_max_of_le_right (hh i e)
  apply graph_weight hs hb hj.nonneg ha
  · exact fun i => le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm i) hlin.le) hs.le) ht
  · intro i j ne
    apply le_trans _ hp'
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases e : j = x
    · rw [mul_comm (degree H i)]
      exact mul_le_mul (hm j) (hh i (ne_of_ne_of_eq ne e)) (degree_nonneg ..) (le_max_of_le_right hp)
    exact mul_le_mul (hm i) (hh j e) (degree_nonneg ..) (le_max_of_le_right hp)
  rcases hg with ⟨hle,hg⟩|⟨hle,hg⟩
  · exact scale_loss hs hg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (graph_quadratic hu hem (fun i _ => (hm i).trans hle) (by simp))
  have h (i : V) (_ : i ∈ X) : degree (outside H x) i ≤ u := by
    by_cases e : i = x
    · subst i
      have eq : (outside H x).filter (x ∈ ·) = ∅ := by ext; simp
      simpa [degree,eq] using hem
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..))))
      ((hh i e).trans hle)
  have g := scale_loss hs hg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (graph_quadratic ((filter_subset ..).trans hu) hem h (graph_outside hu x))
  have eq := degree_outside H x
  unfold outside at eq
  linarith only [g,congrArg (fun z => p.scale*z) eq]

end Four
end Furedi.Small
