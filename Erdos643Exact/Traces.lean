module

public import Erdos643Exact.Reduction
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Missing traces and common completions, PROOF.md §3.
We store a trace together with its centre, i.e. as a missing star edge. -/

@[expose] public section


open Finset
namespace Furedi

variable {V : Type*} [DecidableEq V] {X A B C D Z W : Finset V}
    {F H : Finset (Finset V)} {k h : ℕ} {x : V}

def missing (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) :=
  star X k x \ F

@[simp] lemma mem_missing : A ∈ missing X k F x ↔ A ∈ star X k x ∧ A ∉ F := mem_sdiff

lemma missing_anti (hs : H ⊆ F) : missing X k F x ⊆ missing X k H x :=
  fun _ ha => mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, fun h => (mem_sdiff.mp ha).2 (hs h)⟩

lemma card_balance (hk : 0 < k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k) :
    F.card + (missing X k F x).card =
      (X.card - 1).choose (k - 1) + (outside F x).card := by
  have e : F \ star X k x = outside F x := by
    ext A
    by_cases ha : A ∈ F
    · obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hu ha)
      simp [ha, hs, hc]
    · simp [ha]
  rw [missing, ← e, ← card_star hx hk, Nat.add_comm, card_sdiff_add_card,
      Nat.add_comm (star X k x).card, card_sdiff_add_card, union_comm]

lemma outside_eq (hk : 0 < k) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : F.card = bound X.card k) :
    (outside F x).card = (missing X k F x).card + (X.card - 1) / k := by
  unfold bound at hf
  have := card_balance hk hx hu
  omega

/-- Lemma 1. No sizes are needed beyond nonemptiness and disjointness. -/
lemma Admissible.common_completions (hf : Admissible F) (ha : A.Nonempty)
    (hz : Z.Nonempty) (hab : Disjoint A B)
    (hz' : Disjoint Z (A ∪ B)) (hw : Disjoint W (A ∪ B))
    (haz : A ∪ Z ∈ F) (hbz : B ∪ Z ∈ F) (haw : A ∪ W ∈ F) (hbw : B ∪ W ∈ F) :
    ¬ Disjoint Z W := by
  intro hzw
  rw [disjoint_union_right] at hz' hw
  have d₁ : Disjoint (A ∪ Z) (B ∪ W) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hab, hw.1.symm⟩, hz'.2, hzw⟩
  have d₂ : Disjoint (A ∪ W) (B ∪ Z) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hab, hz'.1.symm⟩, hw.2, hzw.symm⟩
  rcases hf haz hbw haw hbz d₁ d₂ (by ac_rfl) with he|he
  · obtain ⟨p, hp⟩ := hz
    have e := partner_eq hz'.1.symm hw.1.symm he
    exact disjoint_left.mp hzw hp (e ▸ hp)
  · obtain ⟨p, hp⟩ := ha
    rw [union_comm A, union_comm B] at he
    have e := partner_eq hz'.1 hz'.2 he
    exact disjoint_left.mp hab hp (e ▸ hp)

/-- Number of completions of two outside edges and the centre to a 2k-set. -/
def weight (c h : ℕ) := (c + h - 1).choose c

lemma weight_mono {i j : ℕ} (c : ℕ) (hij : i ≤ j) : weight c i ≤ weight c j :=
  Nat.choose_le_choose _ (by omega)

@[simp] lemma weight_one (c : ℕ) : weight c 1 = 1 := by simp [weight]

@[simp] lemma weight_two (c : ℕ) : weight c 2 = c + 1 := by
  unfold weight
  rw [Nat.choose_symm_of_eq_add (b := 1) (by omega), Nat.choose_one_right]
  omega

/-- Missing edges containing a prescribed set. -/
def through (H : Finset (Finset V)) (A : Finset V) := H.filter (A ⊆ ·)

@[simp] lemma mem_through : B ∈ through H A ↔ B ∈ H ∧ A ⊆ B := mem_filter

/-- Lemma 2, before discarding the information on the two differences.
Recover the entire 2k-set from either missing complement. -/
lemma missing_cover (hn : 2*k+1 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (ha : A ∈ outside F x) (hb : B ∈ outside F x)
    (hne : A ≠ B) (hh : (A ∩ B).card = h) (hp : 1 ≤ h) :
    weight (X.card - 2*k) h ≤
      (through (missing X k F x) (A \ B) ∪ through (missing X k F x) (B \ A)).card := by
  obtain ⟨fa, xa⟩ := mem_outside.mp ha
  obtain ⟨fb, xb⟩ := mem_outside.mp hb
  obtain ⟨sa, ca⟩ := mem_powersetCard.mp (hu fa)
  obtain ⟨sb, cb⟩ := mem_powersetCard.mp (hu fb)
  let U := insert x (A ∪ B)
  have su : U ⊆ X := insert_subset hx (union_subset sa sb)
  have cu : U.card + h = 2*k + 1 := by
    unfold U
    rw [card_insert_of_notMem (by simp [xa, xb])]
    have := card_union_add_card_inter A B
    omega
  have eq : (through (X.powersetCard (2*k)) U).card = weight (X.card - 2*k) h := by
    rw [through, card_filter_powersetCard_subset _ _ _ su (by omega), weight,
      show X.card - U.card = X.card - 2*k + h - 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [← eq]
  apply card_le_card_of_surjOn (fun T => (A ∪ B) ∪ T)
  intro W hw
  obtain ⟨hw', us⟩ := mem_through.mp hw
  obtain ⟨sw, cw⟩ := mem_powersetCard.mp hw'
  have xw := us (mem_insert_self x (A ∪ B))
  have abw : A ∪ B ⊆ W := (subset_insert _ _).trans us
  have aw : A ⊆ W := subset_union_left.trans abw
  have bw : B ⊆ W := subset_union_right.trans abw
  have key : W \ A ∉ F ∨ W \ B ∉ F := by
    by_contra! h
    rcases hf fa h.1 fb h.2 disjoint_sdiff_self_right disjoint_sdiff_self_right
        (by rw [union_sdiff_of_subset aw, union_sdiff_of_subset bw]) with e|e
    · exact hne e
    · exact xa (e.symm ▸ mem_sdiff.mpr ⟨xw, xb⟩)
  have aux : ∀ ⦃P Q : Finset V⦄, P ⊆ W → Q ⊆ W → P.card = k → x ∉ P → W \ P ∉ F →
      W \ P ∈ through (missing X k F x) (Q \ P) := by
    intro P Q pw qw cp xp hm
    refine mem_through.mpr ⟨mem_missing.mpr ⟨mem_star.mpr ⟨sdiff_subset.trans sw,
      ?_, mem_sdiff.mpr ⟨xw, xp⟩⟩, hm⟩, ?_⟩
    · rw [card_sdiff_of_subset pw]; omega
    · intro p h
      exact mem_sdiff.mpr ⟨qw (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  rcases key with e|e
  · refine ⟨W \ A, mem_union_right _ (aux aw bw ca xa e), ?_⟩
    exact Subset.antisymm (union_subset abw sdiff_subset) (by
      intro p hp
      by_cases h : p ∈ A
      · exact mem_union_left _ (mem_union_left _ h)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hp, h⟩))
  · refine ⟨W \ B, mem_union_left _ (aux bw aw cb xb e), ?_⟩
    exact Subset.antisymm (union_subset abw sdiff_subset) (by
      intro p hp
      by_cases h : p ∈ B
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hp, h⟩))

lemma weight_le_missing (hn : 2*k+1 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (ha : A ∈ outside F x) (hb : B ∈ outside F x)
    (hne : A ≠ B) (hh : (A ∩ B).card = h) (hp : 1 ≤ h) :
    weight (X.card - 2*k) h ≤ (missing X k F x).card :=
  (missing_cover hn hx hu hf ha hb hne hh hp).trans
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))

def heavy (X : Finset V) (k : ℕ) (F : Finset (Finset V)) (x : V) (h : ℕ) :=
  ((X.erase x).powersetCard (k-h)).filter fun T =>
    weight (X.card - 2*k) h ≤ 2 * (through (missing X k F x) T).card

lemma heavy_diff (hn : 2*k+1 ≤ X.card) (hx : x ∈ X) (hu : F ⊆ X.powersetCard k)
    (hf : Admissible F) (ha : A ∈ outside F x) (hb : B ∈ outside F x)
    (hne : A ≠ B) (hh : (A ∩ B).card = h) (hp : 1 ≤ h) :
    A \ B ∈ heavy X k F x h ∨ B \ A ∈ heavy X k F x h := by
  have hm := (missing_cover hn hx hu hf ha hb hne hh hp).trans (card_union_le _ _)
  obtain ⟨sa, ca⟩ := mem_powersetCard.mp (outside_sub hu ha)
  obtain ⟨sb, cb⟩ := mem_powersetCard.mp (outside_sub hu hb)
  have a : A \ B ∈ (X.erase x).powersetCard (k-h) := mem_powersetCard.mpr
    ⟨sdiff_subset.trans sa, by rw [card_sdiff, inter_comm, hh, ca]⟩
  have b : B \ A ∈ (X.erase x).powersetCard (k-h) := mem_powersetCard.mpr
    ⟨sdiff_subset.trans sb, by rw [card_sdiff, hh, cb]⟩
  simp only [heavy, mem_filter, a, b, true_and]
  omega

/-- Double count containments between heavy sets and missing traces. -/
lemma heavy_bound (hp : 1 ≤ h) (hh : h ≤ k) :
    (heavy X k F x h).card * weight (X.card - 2*k) h ≤
      2 * ((missing X k F x).card * (k-1).choose (h-1)) := by
  let w := weight (X.card - 2*k) h
  have b : (heavy X k F x h).card * ((w + 1) / 2) ≤
      (missing X k F x).card * (k-1).choose (h-1) := by
    apply card_mul_le_card_mul (· ⊆ ·)
    · intro T ht
      have ht' : w ≤ 2 * (through (missing X k F x) T).card := (mem_filter.mp ht).2
      change (w + 1) / 2 ≤ (through (missing X k F x) T).card
      omega
    · intro E he
      obtain ⟨_, ce, xe⟩ := mem_star.mp (mem_missing.mp he).1
      rw [← Nat.choose_symm_of_eq_add (n := k - 1) (a := k - h) (b := h - 1) (by omega),
        ← ce, ← card_erase_of_mem xe, ← card_powersetCard]
      apply card_le_card
      intro T ht
      obtain ⟨ht', te⟩ := mem_filter.mp ht
      obtain ⟨ts, tc⟩ := mem_powersetCard.mp (mem_filter.mp ht').1
      exact mem_powersetCard.mpr ⟨fun p h => mem_erase.mpr
        ⟨(mem_erase.mp (ts h)).1, te h⟩, tc⟩
  calc
    _ ≤ (heavy X k F x h).card * (2 * ((w + 1) / 2)) :=
      Nat.mul_le_mul_left _ (show w ≤ _ by omega)
    _ ≤ _ := by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 2 b

/-- At h=1 the heavy sets are exactly the missing traces. -/
lemma heavy_one_iff (hk : 0 < k) :
    A ∈ heavy X k F x 1 ↔ x ∉ A ∧ insert x A ∈ missing X k F x := by
  constructor
  · intro h
    obtain ⟨hs, hw⟩ := mem_filter.mp h
    obtain ⟨ha, hc⟩ := mem_powersetCard.mp hs
    have hxa : x ∉ A := fun h => notMem_erase _ _ (ha h)
    rw [weight_one] at hw
    obtain ⟨E, he⟩ := card_pos.mp (show 0 < (through (missing X k F x) A).card by omega)
    obtain ⟨hm, hsub⟩ := mem_through.mp he
    obtain ⟨_, ce, xe⟩ := mem_star.mp (mem_missing.mp hm).1
    have eq := eq_of_subset_of_card_le (insert_subset xe hsub)
      (by rw [card_insert_of_notMem hxa]; omega)
    exact ⟨hxa, eq.symm ▸ hm⟩
  · rintro ⟨hxa, hm⟩
    obtain ⟨hs, hc, _⟩ := mem_star.mp (mem_missing.mp hm).1
    rw [card_insert_of_notMem hxa] at hc
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by omega⟩, ?_⟩
    · intro p hp
      exact mem_erase.mpr ⟨fun e => hxa (e ▸ hp), hs (mem_insert_of_mem hp)⟩
    · have := card_pos.mpr (show (through (missing X k F x) A).Nonempty from
        ⟨_, mem_through.mpr ⟨hm, subset_insert _ _⟩⟩)
      rw [weight_one]
      omega

lemma card_heavy_one (hk : 0 < k) :
    (heavy X k F x 1).card = (missing X k F x).card := by
  apply card_bij (fun A _ => insert x A)
  · exact fun _ ha => ((heavy_one_iff hk).mp ha).2
  · intro A ha B hb he
    have h := congrArg (fun T : Finset V => T.erase x) he
    simpa [((heavy_one_iff hk).mp ha).1, ((heavy_one_iff hk).mp hb).1] using h
  · intro E he
    have xe := (mem_star.mp (mem_missing.mp he).1).2.2
    exact ⟨E.erase x, (heavy_one_iff hk).mpr
      ⟨notMem_erase _ _, by rwa [insert_erase xe]⟩, insert_erase xe⟩

end Furedi
