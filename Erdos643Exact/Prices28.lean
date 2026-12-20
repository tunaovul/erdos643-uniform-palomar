module

public import Erdos643Exact.PriceCover

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Kernel certificates for maximum degrees at rank four. -/

@[expose] public section

namespace Furedi.Small.Four
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private theorem priceBand28_419 : Covered 28 419 908 :=
  certify ⟨100000000,580500000,2835000000,255759455,255759455,3396479500,877159991,0,1367989,1367989,2101135⟩
    .whole (by decide +kernel)

private theorem priceBand28_909 : Covered 28 909 950 :=
  certify ⟨100000000,580500000,2835000000,255759455,255759455,3396479500,818970543,0,1512201,1512201,2650959⟩
    .whole (by decide +kernel)

private theorem priceBand28_951 : Covered 28 951 952 :=
  certify ⟨100000000,580500000,2835000000,255759455,255759455,3396479500,810179747,0,1529757,1529757,2633403⟩
    .whole (by decide +kernel)

private theorem priceBand28_953 : Covered 28 953 957 :=
  certify ⟨100000000,580500000,2835000000,255759455,255759455,3396479500,835752594,0,1674732,1416247,2766040⟩
    (.grid 25) (by decide +kernel)

theorem prices28 : Covered 28 (first4 28) (last4 28) :=
  priceBand28_419.join (priceBand28_909.join (priceBand28_951.join (priceBand28_953)))

private theorem priceBand29_453 : Covered 29 453 1040 :=
  certify ⟨100000000,602000000,2940000000,255365505,255365505,3522373717,989009089,0,1245573,1245573,2276576⟩
    .whole (by decide +kernel)

private theorem priceBand29_1041 : Covered 29 1041 1092 :=
  certify ⟨100000000,602000000,2940000000,255365505,255365505,3522373717,825838447,0,1516031,1516031,2609074⟩
    .whole (by decide +kernel)

private theorem priceBand29_1093 : Covered 29 1093 1099 :=
  certify ⟨100000000,602000000,2940000000,255365505,255365505,3522373717,804902263,0,1546956,1546956,2791024⟩
    .whole (by decide +kernel)

private theorem priceBand29_1100 : Covered 29 1100 1100 :=
  certify ⟨100000000,602000000,2940000000,255365505,255365505,3522373717,799750492,0,1554565,1554565,2794923⟩
    .whole (by decide +kernel)

private theorem priceBand29_1101 : Covered 29 1101 1132 :=
  certify ⟨100000000,602000000,2940000000,255365505,255365505,3522373717,795879561,0,1692729,1482246,0⟩
    (.grid 21) (by decide +kernel)

theorem prices29 : Covered 29 (first4 29) (last4 29) :=
  priceBand29_453.join (priceBand29_1041.join (priceBand29_1093.join (priceBand29_1100.join (priceBand29_1101))))

private theorem priceBand30_489 : Covered 30 489 1204 :=
  certify ⟨100000000,623500000,3045000000,254999247,254999247,3648310502,916882734,0,1337695,1337695,2259939⟩
    .whole (by decide +kernel)

private theorem priceBand30_1205 : Covered 30 1205 1242 :=
  certify ⟨100000000,623500000,2755000000,256080191,256080191,3655220286,847893328,0,1497032,1497032,2525446⟩
    .whole (by decide +kernel)

private theorem priceBand30_1243 : Covered 30 1243 1244 :=
  certify ⟨100000000,623500000,3045000000,254999247,254999247,3648310502,847543348,0,1501491,1501491,2513339⟩
    .whole (by decide +kernel)

private theorem priceBand30_1245 : Covered 30 1245 1337 :=
  certify ⟨100000000,623500000,3045000000,254999247,254999247,3648310502,784725921,0,1788326,1474197,0⟩
    (.grid 19) (by decide +kernel)

theorem prices30 : Covered 30 (first4 30) (last4 30) :=
  priceBand30_489.join (priceBand30_1205.join (priceBand30_1243.join (priceBand30_1245)))

end Furedi.Small.Four
