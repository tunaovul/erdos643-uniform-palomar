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

private theorem priceBand24_296 : Covered 24 296 394 :=
  certify ⟨100000000,494500000,2185000000,259063449,259063449,2900507979,1026578022,0,845753,845753,2170693⟩
    .whole (by decide +kernel)

theorem prices24 : Covered 24 (first4 24) (last4 24) :=
  priceBand24_296

private theorem priceBand25_325 : Covered 25 325 497 :=
  certify ⟨100000000,516000000,2280000000,258460015,258460015,3026135047,938676394,0,1078393,1078393,1970740⟩
    .whole (by decide +kernel)

theorem prices25 : Covered 25 (first4 25) (last4 25) :=
  priceBand25_325

private theorem priceBand26_355 : Covered 26 355 627 :=
  certify ⟨100000000,537500000,2375000000,257906031,257906031,3151837154,947239711,0,1157998,1157998,2088295⟩
    .whole (by decide +kernel)

theorem prices26 : Covered 26 (first4 26) (last4 26) :=
  priceBand26_355

private theorem priceBand27_387 : Covered 27 387 779 :=
  certify ⟨100000000,559000000,2730000000,256184359,256184359,3270633501,904878344,0,1309735,1309735,2271286⟩
    .whole (by decide +kernel)

private theorem priceBand27_780 : Covered 27 780 785 :=
  certify ⟨100000000,559000000,2470000000,257395661,257395661,3277604349,883485128,0,1363006,1363006,2240373⟩
    .whole (by decide +kernel)

theorem prices27 : Covered 27 (first4 27) (last4 27) :=
  priceBand27_387.join priceBand27_780

end Furedi.Small.Four
