module

public import Erdos643Exact.SixRow

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Ten rational first-moment certificates. -/

@[expose] public section

noncomputable section
namespace Furedi.Small.Weighted

lemma six_root119 : RootTest (6-2) 2.18 1.6 1.054 0.0259 0.923 1.927 1.501 := by
  constructor
  all_goals try norm_num
  refine ⟨1.327,?_⟩
  norm_num

lemma six_root120 : RootTest (6-2) 2.14 1.6 1.065 0.0265 0.924 1.9825 1.521 := by
  constructor
  all_goals try norm_num
  refine ⟨1.356,?_⟩
  norm_num

lemma six_root125 : RootTest (6-2) 1.97 1.6 1.091 0.0278 0.917 1.9455 1.506 := by
  constructor
  all_goals try norm_num
  refine ⟨1.352,?_⟩
  norm_num

lemma six_root141 : RootTest (6-2) 1.81 1.6 1.127 0.0298 0.914 2.0135 1.541 := by
  constructor
  all_goals try norm_num
  refine ⟨1.398,?_⟩
  norm_num

lemma six_root178 : RootTest (6-2) 1.87 1.6 1.165 0.0325 0.912 2.1325 1.618 := by
  constructor
  all_goals try norm_num
  refine ⟨1.467,?_⟩
  norm_num

lemma six_root242 : RootTest (6-2) 1.89 1.6 1.179 0.0372 0.905 2.2395 1.686 := by
  constructor
  all_goals try norm_num
  refine ⟨1.52,?_⟩
  norm_num

lemma six_root303 : RootTest (6-2) 2 1.6 1.174 0.0398 0.903 2.312 1.727 := by
  constructor
  all_goals try norm_num
  refine ⟨1.55,?_⟩
  norm_num

lemma six_root333 : RootTest (6-2) 2.06 1.6 1.286 0.0362 0.908 2.293 1.767 := by
  constructor
  all_goals try norm_num
  refine ⟨1.594,?_⟩
  norm_num

lemma six_root402 : RootTest (6-2) 2.27 1.6 1.416 0.03 0.923 2.333 1.838 := by
  constructor
  all_goals try norm_num
  refine ⟨1.675,?_⟩
  norm_num

lemma six_root458 : RootTest (6-2) 2.34 1.6 1.46 0.0263 0.927 2.23 1.822 := by
  constructor
  all_goals try norm_num
  refine ⟨1.658,?_⟩
  norm_num

end Furedi.Small.Weighted
