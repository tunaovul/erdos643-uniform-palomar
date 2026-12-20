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

private theorem priceBand31_525 : Covered 31 525 1349 :=
  certify ⟨100000000,645000000,3150000000,254657861,254657861,3774285055,1041764023,0,1216068,1216068,2262548⟩
    .whole (by decide +kernel)

private theorem priceBand31_1350 : Covered 31 1350 1443 :=
  certify ⟨100000000,645000000,3150000000,254657861,254657861,3774285055,696408733,0,1679147,1679147,0⟩
    .whole (by decide +kernel)

private theorem priceBand31_1444 : Covered 31 1444 1448 :=
  certify ⟨100000000,645000000,3150000000,254657861,254657861,3774285055,704804468,0,1679147,1679147,0⟩
    .whole (by decide +kernel)

private theorem priceBand31_1449 : Covered 31 1449 1449 :=
  certify ⟨100000000,645000000,3150000000,254657861,254657861,3774285055,706483615,0,1679147,1679147,0⟩
    .whole (by decide +kernel)

private theorem priceBand31_1450 : Covered 31 1450 1565 :=
  certify ⟨100000000,645000000,3150000000,254657861,254657861,3774285055,834186323,0,1699928,1420586,0⟩
    (.grid 17) (by decide +kernel)

theorem prices31 : Covered 31 (first4 31) (last4 31) :=
  priceBand31_525.join (priceBand31_1350.join (priceBand31_1444.join (priceBand31_1449.join (priceBand31_1450))))

private theorem priceBand32_563 : Covered 32 563 1530 :=
  certify ⟨100000000,666500000,3255000000,254338898,254338898,3900293275,1010263847,0,1252973,1252973,2226211⟩
    .whole (by decide +kernel)

private theorem priceBand32_1531 : Covered 32 1531 1628 :=
  certify ⟨100000000,666500000,3255000000,254338898,254338898,3900293275,811108116,0,1552355,1552355,0⟩
    .whole (by decide +kernel)

private theorem priceBand32_1629 : Covered 32 1629 1666 :=
  certify ⟨100000000,666500000,3255000000,254338898,254338898,3900293275,766454524,0,1605451,1605451,0⟩
    .whole (by decide +kernel)

private theorem priceBand32_1667 : Covered 32 1667 1676 :=
  certify ⟨100000000,666500000,3255000000,254338898,254338898,3900293275,756356508,0,1618917,1618917,0⟩
    .whole (by decide +kernel)

private theorem priceBand32_1677 : Covered 32 1677 2017 :=
  certify ⟨100000000,697500000,2557500000,145000000,267547406,3999819675,1030046078,0,1647637,1179463,0⟩
    (.grid 16) (by decide +kernel)

private theorem priceBand32_2018 : Covered 32 2018 2146 :=
  certify ⟨100000000,666500000,2635000000,150000000,265966643,3979973358,1916690846,4076447,0,661643,0⟩
    (.fixed 12) (by decide +kernel)

private theorem priceBand32_2147 : Covered 32 2147 2293 :=
  certify ⟨100000000,697500000,2557500000,145000000,267547406,3999819675,1847729366,8330124,0,658183,0⟩
    (.fixed 11) (by decide +kernel)

private theorem priceBand32_2294 : Covered 32 2294 2638 :=
  certify ⟨100000000,697500000,2557500000,145000000,267547406,3999819675,1747780911,13399701,0,735419,0⟩
    (.fixed 10) (by decide +kernel)

private theorem priceBand32_2639 : Covered 32 2639 3087 :=
  certify ⟨100000000,697500000,2557500000,145000000,267547406,3999819675,1616203193,25846166,0,694790,0⟩
    (.fixed 8) (by decide +kernel)

theorem prices32 : Covered 32 (first4 32) (last4 32) :=
  priceBand32_563.join (priceBand32_1531.join (priceBand32_1629.join (priceBand32_1667.join (priceBand32_1677.join (priceBand32_2018.join (priceBand32_2147.join (priceBand32_2294.join (priceBand32_2639))))))))

private theorem priceBand33_603 : Covered 33 603 1743 :=
  certify ⟨100000000,688000000,3360000000,254040219,254040219,4026331627,867591191,0,1410152,1410152,0⟩
    .whole (by decide +kernel)

private theorem priceBand33_1744 : Covered 33 1744 1824 :=
  certify ⟨100000000,688000000,3360000000,254040219,254040219,4026331627,932782170,0,1432863,1432863,0⟩
    .whole (by decide +kernel)

private theorem priceBand33_1825 : Covered 33 1825 1829 :=
  certify ⟨100000000,688000000,3360000000,254040219,254040219,4026331627,939946481,0,1432863,1432863,0⟩
    .whole (by decide +kernel)

private theorem priceBand33_1830 : Covered 33 1830 2116 :=
  certify ⟨100000000,688000000,3360000000,254040219,254040219,4026331627,1022800016,3762135,1482723,1226538,0⟩
    (.grid 16) (by decide +kernel)

private theorem priceBand33_2117 : Covered 33 2117 2254 :=
  certify ⟨100000000,688000000,2720000000,150000000,265225994,4105362957,2038161296,0,0,634062,0⟩
    (.fixed 13) (by decide +kernel)

private theorem priceBand33_2255 : Covered 33 2255 2738 :=
  certify ⟨100000000,688000000,2720000000,150000000,265225994,4105362957,1938190846,8026406,0,671651,0⟩
    (.fixed 12) (by decide +kernel)

private theorem priceBand33_2739 : Covered 33 2739 3472 :=
  certify ⟨100000000,720000000,2640000000,145000000,266744103,4125358454,1675581876,27482400,0,638712,0⟩
    (.fixed 9) (by decide +kernel)

theorem prices33 : Covered 33 (first4 33) (last4 33) :=
  priceBand33_603.join (priceBand33_1744.join (priceBand33_1825.join (priceBand33_1830.join (priceBand33_2117.join (priceBand33_2255.join (priceBand33_2739))))))

private theorem priceBand34_643 : Covered 34 643 1915 :=
  certify ⟨100000000,709500000,3465000000,253759949,253759949,4152397056,1018600453,0,1275457,1275457,0⟩
    .whole (by decide +kernel)

private theorem priceBand34_1916 : Covered 34 1916 2083 :=
  certify ⟨100000000,709500000,3465000000,253759949,253759949,4152397056,981066361,0,1385466,1385466,0⟩
    .whole (by decide +kernel)

private theorem priceBand34_2084 : Covered 34 2084 2092 :=
  certify ⟨100000000,709500000,3465000000,253759949,253759949,4152397056,993535551,0,1385466,1385466,0⟩
    .whole (by decide +kernel)

private theorem priceBand34_2093 : Covered 34 2093 2093 :=
  certify ⟨100000000,709500000,3465000000,253759949,253759949,4152397056,994921017,0,1385466,1385466,0⟩
    .whole (by decide +kernel)

private theorem priceBand34_2094 : Covered 34 2094 2218 :=
  certify ⟨100000000,709500000,3465000000,253759949,253759949,4152397056,1046159838,2789386,1367995,1111407,0⟩
    (.grid 16) (by decide +kernel)

private theorem priceBand34_2219 : Covered 34 2219 2348 :=
  certify ⟨100000000,709500000,2805000000,150000000,264535839,4230825538,2159638126,0,0,547799,0⟩
    (.fixed 14) (by decide +kernel)

private theorem priceBand34_2349 : Covered 34 2349 2841 :=
  certify ⟨100000000,709500000,2805000000,150000000,264535839,4230825538,2059661296,7141203,0,574028,0⟩
    (.fixed 13) (by decide +kernel)

private theorem priceBand34_2842 : Covered 34 2842 3819 :=
  certify ⟨100000000,742500000,2722500000,145000000,265996039,4250978470,1792780911,25199253,0,619654,0⟩
    (.fixed 10) (by decide +kernel)

theorem prices34 : Covered 34 (first4 34) (last4 34) :=
  priceBand34_643.join (priceBand34_1916.join (priceBand34_2084.join (priceBand34_2093.join (priceBand34_2094.join (priceBand34_2219.join (priceBand34_2349.join (priceBand34_2842)))))))

end Furedi.Small.Four
