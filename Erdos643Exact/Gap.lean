module

public import Erdos643Exact.Moments
public import Mathlib.Algebra.BigOperators.Field

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Spectral gap on the subspace orthogonal to the constants and point indicators.

Rather than choosing bases for the eigenspaces, we solve (A − a)y = f by descending
induction on the first possible nonzero moment. This also gives an orthogonal splitting
at each level, using only sums on the slice. -/

@[expose] public section

open Finset

namespace Furedi

variable {V : Type*} [DecidableEq V] {X : Finset V} {S : Finset (Finset V)}
    {f g u : Finset V → ℝ} {n k j l : ℕ} {a : ℝ}

lemma abs_eigen (n k j : ℕ) :
    |eigen n k j| = ((n-k-j).choose (n-2*k) : ℝ) := by
  simp [eigen, abs_mul, abs_pow]

lemma eigen_distinct (hn : 2*k+1 ≤ n) (hjl : j < l) (hl : l ≤ k) :
    eigen n k j ≠ eigen n k l := by
  intro he
  have h := congrArg abs he
  rw [abs_eigen, abs_eigen] at h
  have hlt : (n-k-l).choose (n-2*k) < (n-k-j).choose (n-2*k) := by
    apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (show n-k-l+1 ≤ n-k-j by omega))
    rw [Nat.choose_succ_left _ _ (by omega)]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  exact (ne_of_lt (show ((n-k-l).choose (n-2*k) : ℝ) < _ by exact_mod_cast hlt)) h.symm

lemma eigen_lower (n k : ℕ) (hj : 2 ≤ j) :
    -((n-k-3).choose (n-2*k) : ℝ) ≤ eigen n k j := by
  rcases hj.eq_or_lt with rfl|h
  · simp [eigen]
    exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  apply le_trans _ (neg_abs_le _)
  rw [abs_eigen, neg_le_neg_iff]
  exact_mod_cast Nat.choose_le_choose (n-2*k) (show n-k-j ≤ n-k-3 by omega)

lemma adj_sub (S : Finset (Finset V)) (f g : Finset V → ℝ) (A : Finset V) :
    adj S (fun B => f B - g B) A = adj S f A - adj S g A := sum_sub_distrib f g

lemma Vanish.solve (hn : 2*k+1 ≤ X.card) (hj : j ≤ k+1)
    (hv : Vanish X k j f)
    (ha : ∀ l, j ≤ l → l ≤ k → a ≠ eigen X.card k l) :
    ∃ y, Vanish X k j y ∧ ∀ A ∈ X.powersetCard k,
      adj (X.powersetCard k) y A - a * y A = f A := by
  induction hj using Nat.decreasingInduction generalizing f with
  | self =>
    refine ⟨fun _ => 0, fun I _ _ => by simp [moment], ?_⟩
    intro A hA
    simp [adj, hv.zero hA]
  | of_succ j hj ih =>
    have h : j ≤ k := by omega
    obtain ⟨y, hy, he⟩ := ih (hv.step (by omega) h) (fun l hl => ha l (by omega))
    let b := eigen X.card k j
    have hab : b - a ≠ 0 := sub_ne_zero.mpr (ha j le_rfl h).symm
    refine ⟨fun A => (f A - y A) / (b - a), ?_, ?_⟩
    · intro I hI hi
      have h₁ := hv I hI hi
      have h₂ := hy I hI (by omega)
      unfold moment at *
      rw [← sum_div, sum_sub_distrib, h₁, h₂, sub_zero, zero_div]
    · intro A hA
      have h' : adj (X.powersetCard k) y A - a * y A =
          adj (X.powersetCard k) f A - b * f A := he A hA
      have he' : adj (X.powersetCard k) (fun B => (f B - y B) / (b-a)) A =
          (adj (X.powersetCard k) f A - adj (X.powersetCard k) y A) / (b-a) := by
        unfold adj
        rw [← sum_div, sum_sub_distrib]
      rw [he']
      field_simp
      linarith

omit [DecidableEq V] in
lemma dot_nonneg (S : Finset (Finset V)) (f : Finset V → ℝ) : 0 ≤ dot S f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq V] in
lemma dot_sub_left (S : Finset (Finset V)) (f g u : Finset V → ℝ) :
    dot S (fun A => f A - g A) u = dot S f u - dot S g u := by
  simp [dot, sub_mul, sum_sub_distrib]

omit [DecidableEq V] in
lemma dot_sub_right (S : Finset (Finset V)) (f g u : Finset V → ℝ) :
    dot S u (fun A => f A - g A) = dot S u f - dot S u g := by
  simp [dot, mul_sub, sum_sub_distrib]

omit [DecidableEq V] in
lemma dot_scale (h : ∀ A ∈ S, f A = a * g A) (u : Finset V → ℝ) :
    dot S f u = a * dot S g u := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun A ha => by rw [h A ha, mul_assoc]

lemma ortho_of_shift {y : Finset V → ℝ} (hu : ∀ A ∈ S, adj S u A = a * u A)
    (hy : ∀ A ∈ S, adj S y A - a * y A = g A) :
    dot S u g = 0 := by
  have h : dot S y (adj S u) = a * dot S u y := by
    rw [dot_comm, dot_scale hu]
  rw [dot_adj] at h
  rw [dot_comm]
  calc
    _ = dot S (adj S y) u - a * dot S y u := by
      unfold dot
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun A ha => by rw [← hy A ha]; ring
    _ = 0 := by rw [h, dot_comm S y, sub_self]

/-- Remove the eigenspace at the current level, leaving all lower moments zero. -/
lemma Vanish.split (hn : 2*k+1 ≤ X.card) (hj : j ≤ k) (hv : Vanish X k j f) :
    ∃ g, Vanish X k (j+1) g ∧
      (∀ A ∈ X.powersetCard k, adj (X.powersetCard k) (fun B => f B - g B) A =
        eigen X.card k j * (f A - g A)) ∧
      dot (X.powersetCard k) (fun B => f B - g B) g = 0 := by
  have ha : ∀ l, j+1 ≤ l → l ≤ k → eigen X.card k j ≠ eigen X.card k l :=
    fun _ hl hk => eigen_distinct hn hl hk
  obtain ⟨g, hg, he⟩ := Vanish.solve hn (by omega) (hv.step (by omega) hj) ha
  have hu : ∀ A ∈ X.powersetCard k, adj (X.powersetCard k) (fun B => f B - g B) A =
      eigen X.card k j * (f A - g A) := by
    intro A hA
    rw [adj_sub, mul_sub]
    linarith [he A hA]
  obtain ⟨y, _, hy⟩ := Vanish.solve hn (by omega) hg ha
  exact ⟨g, hg, hu, ortho_of_shift hu hy⟩

/-- Pythagoras for the squared norm and for the adjacency quadratic form. -/
lemma split_energy (he : ∀ A ∈ S, adj S (fun B => f B - g B) A = a * (f A - g A))
    (ho : dot S (fun B => f B - g B) g = 0) :
    dot S f f = dot S g g + dot S (fun B => f B - g B) (fun B => f B - g B) ∧
    dot S (adj S f) f = dot S (adj S g) g +
      a * dot S (fun B => f B - g B) (fun B => f B - g B) := by
  have hg := dot_scale (g := fun B => f B - g B) he g
  have hf := dot_scale (g := fun B => f B - g B) he f
  simp only [show adj S (fun B => f B - g B) = fun A => adj S f A - adj S g A from
    funext (adj_sub S f g), dot_sub_left, ho, mul_zero] at hg hf
  rw [dot_sub_left] at ho
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm S g f]
  have e : dot S (adj S g) f = dot S (adj S f) g := by rw [← dot_adj, dot_comm]
  rw [dot_comm S g f] at hf
  constructor <;> linarith [congrArg (a * ·) ho]

lemma Vanish.energy (hn : 2*k+1 ≤ X.card) (hj : j ≤ k+1) (hj' : 2 ≤ j)
    (hv : Vanish X k j f) :
    -((X.card-k-3).choose (X.card-2*k) : ℝ) * dot (X.powersetCard k) f f ≤
      dot (X.powersetCard k) (adj (X.powersetCard k) f) f := by
  induction hj using Nat.decreasingInduction generalizing f with
  | self =>
    have zero : ∀ g, dot (X.powersetCard k) g f = 0 :=
      fun g => sum_eq_zero fun A ha => by rw [hv.zero ha, mul_zero]
    rw [zero, zero, mul_zero]
  | of_succ j hj ih =>
    obtain ⟨g,hg,he,ho⟩ := Vanish.split hn (by omega) hv
    obtain ⟨h₁,h₂⟩ := split_energy he ho
    rw [h₁, h₂, mul_add]
    exact add_le_add (ih (by omega) hg)
      (mul_le_mul_of_nonneg_right (eigen_lower _ _ hj') (dot_nonneg _ _))

end Furedi
