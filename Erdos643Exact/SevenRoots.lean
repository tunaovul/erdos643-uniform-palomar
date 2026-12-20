module

public import Erdos643Exact.SevenMoment

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The three numerical tangent estimates. -/

@[expose] public section

noncomputable section
namespace Furedi.Small.Weighted

lemma root7_250 : RootTest (7-2) 5.76 1.6 1.45 0.0232 0.924 2.725 2.623 := by
  constructor
  all_goals try norm_num
  refine ⟨1.857,?_⟩
  norm_num

lemma root7_320 : RootTest (7-2) 4.5 1.6 1.85 0.0232 0.924 2.925 2.59 := by
  constructor
  all_goals try norm_num
  refine ⟨2.14,?_⟩
  norm_num

lemma root7_520 : RootTest (7-2) 2.8 1.6 1.65 0.0385 0.891 3.175 2.43 := by
  constructor
  all_goals try norm_num
  refine ⟨2.145,?_⟩
  norm_num

end Furedi.Small.Weighted
