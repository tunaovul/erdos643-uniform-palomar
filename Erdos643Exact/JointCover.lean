module

public import Erdos643Exact.SmallSide

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Contributions in the triangle and isolated-cover cases. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small
open Spectral Columns
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

variable {T U : Finset V} {s : ℝ} {y z w i j l : V} {H : Finset (Finset V)}

omit [DecidableEq V] in
lemma cover_swap (h : Cover H i j) : Cover H j i := fun A ha => (h A ha).symm

lemma triangle_joint (hk : 5 ≤ k) (hs : 0 < s)
    (a : Cover (common X k F y z) i j) (b : Cover (common X k F y z) i l)
    (c : Cover (common X k F y z) j l) :
    ∑ w ∈ X, joint X k F s w y z ≤ 3 := by
  let D : Finset V := {i,j,l}
  have hd : D.card ≤ 3 := (card_insert_le ..).trans (by
    have := card_insert_le j ({l}:Finset V)
    rw [card_singleton] at this
    omega)
  have h : ∀ w ∈ X \ D, records (common X k F y z) w ⊆ ∅ := by
    intro w hw r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨u,v⟩ := mem_product.mp e
    have d : ∀ t ∈ D, t ∈ r.1 → t ∉ r.2 := by
      intro t ht h₁ h₂
      have h : t ∈ ({w}:Finset V) := g ▸ mem_inter.mpr ⟨h₁,h₂⟩
      exact (mem_sdiff.mp hw).2 ((mem_singleton.mp h) ▸ ht)
    have ai := d i (by simp [D])
    have aj := d j (by simp [D])
    have al := d l (by simp [D])
    have a₁ := a _ u
    have a₂ := a _ v
    have b₁ := b _ u
    have b₂ := b _ v
    have c₁ := c _ u
    have c₂ := c _ v
    tauto
  have h' := joint_sum_bound (by omega : 4 ≤ k) hs sdiff_subset h
  simp only [card_empty,Nat.cast_zero,zero_div] at h'
  exact (joint_out hs hd).trans (by norm_num; linarith)

lemma isolated_joint (hk : 5 ≤ k) (hs : 0 < s)
    (he : 5*((k-1:ℕ):ℝ)^2*((X.card-2).choose (k-4):ℝ) ≤ s)
    (a : Cover (common X k F y z) i j)
    (b : (outside (common X k F y z) i).card ≤ (k-1)^2*(X.card-2).choose (k-4))
    (c : (outside (common X k F y z) j).card ≤ (k-1)^2*(X.card-2).choose (k-4)) :
    ∑ w ∈ X, joint X k F s w y z ≤ 3 := by
  let H := common X k F y z
  let A := outside H i
  let B := outside H j
  let E := (A ×ˢ B) ∪ (B ×ˢ A)
  have h : ∀ w ∈ X \ {i,j}, records H w ⊆ E := by
    intro w hw r hr
    obtain ⟨e,g⟩ := mem_filter.mp hr
    obtain ⟨u,v⟩ := mem_product.mp e
    have d : ∀ t ∈ ({i,j}:Finset V), t ∈ r.1 → t ∉ r.2 := by
      intro t ht h₁ h₂
      have h : t ∈ ({w}:Finset V) := g ▸ mem_inter.mpr ⟨h₁,h₂⟩
      exact (mem_sdiff.mp hw).2 ((mem_singleton.mp h) ▸ ht)
    have ai := d i (by simp)
    have aj := d j (by simp)
    have a₁ := a _ u
    have a₂ := a _ v
    simp only [E,A,B,mem_union,mem_product,mem_outside,u,v,true_and]
    tauto
  have h' := joint_sum_bound (by omega : 4 ≤ k) hs sdiff_subset h
  have g : E.card ≤ 2*((k-1)^2*(X.card-2).choose (k-4))^2 := by
    apply (card_union_le ..).trans
    rw [card_product,card_product,two_mul,sq ((k-1)^2*_)]
    exact Nat.add_le_add (Nat.mul_le_mul b c) (Nat.mul_le_mul c b)
  have e : (E.card:ℝ)/(0.4*s)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have e' := Nat.cast_le (α := ℝ) |>.mpr g
    push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at e'
    linarith only [e',pow_le_pow_left₀ (by positivity) he 2,sq_nonneg s]
  have d : ({i,j}:Finset V).card ≤ 2 := (card_insert_le ..).trans (by simp)
  exact (joint_out hs d).trans (by norm_num; linarith only [h',e])

end Furedi.Small
