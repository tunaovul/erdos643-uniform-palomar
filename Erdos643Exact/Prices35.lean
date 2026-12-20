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

private theorem priceBand35_685 : Covered 35 685 2185 :=
  certify ⟨100000000,731000000,3570000000,253496439,253496439,4278486923,1063821575,0,1236886,1236886,0⟩
    .whole (by decide +kernel)

private theorem priceBand35_2186 : Covered 35 2186 2366 :=
  certify ⟨100000000,731000000,3570000000,253496439,253496439,4278486923,1032706259,0,1342342,1342342,0⟩
    .whole (by decide +kernel)

private theorem priceBand35_2367 : Covered 35 2367 2376 :=
  certify ⟨100000000,731000000,3570000000,253496439,253496439,4278486923,1046129670,0,1342342,1342342,0⟩
    .whole (by decide +kernel)

private theorem priceBand35_2377 : Covered 35 2377 2377 :=
  certify ⟨100000000,731000000,3570000000,253496439,253496439,4278486923,1047472011,0,1342342,1342342,0⟩
    .whole (by decide +kernel)

private theorem priceBand35_2378 : Covered 35 2378 2454 :=
  certify ⟨100000000,731000000,2890000000,150000000,263891179,4356353752,2281119621,0,0,479373,0⟩
    (.fixed 15) (by decide +kernel)

private theorem priceBand35_2455 : Covered 35 2455 2947 :=
  certify ⟨100000000,765000000,2805000000,145000000,265297698,4376671485,2215138126,4126107,0,521780,0⟩
    (.fixed 14) (by decide +kernel)

private theorem priceBand35_2948 : Covered 35 2948 4188 :=
  certify ⟨100000000,765000000,2805000000,145000000,265297698,4376671485,1915229366,23959826,0,570473,0⟩
    (.fixed 11) (by decide +kernel)

theorem prices35 : Covered 35 (first4 35) (last4 35) :=
  priceBand35_685.join (priceBand35_2186.join (priceBand35_2367.join (priceBand35_2377.join (priceBand35_2378.join (priceBand35_2455.join (priceBand35_2948))))))

private theorem priceBand36_729 : Covered 36 729 2476 :=
  certify ⟨100000000,752500000,3675000000,253248228,253248228,4404598895,1109387390,0,1200005,1200005,0⟩
    .whole (by decide +kernel)

private theorem priceBand36_2477 : Covered 36 2477 2670 :=
  certify ⟨100000000,752500000,3675000000,253248228,253248228,4404598895,1088991691,0,1299220,1299220,0⟩
    .whole (by decide +kernel)

private theorem priceBand36_2671 : Covered 36 2671 2680 :=
  certify ⟨100000000,752500000,3675000000,253248228,253248228,4404598895,1101983882,0,1299220,1299220,0⟩
    .whole (by decide +kernel)

private theorem priceBand36_2681 : Covered 36 2681 3057 :=
  certify ⟨100000000,787500000,2887500000,145000000,264644274,4502430323,2337619621,0,0,506293,0⟩
    (.fixed 15) (by decide +kernel)

private theorem priceBand36_3058 : Covered 36 3058 4581 :=
  certify ⟨100000000,752500000,2975000000,150000000,263287654,4481941199,2002690846,23234443,0,536180,0⟩
    (.fixed 12) (by decide +kernel)

theorem prices36 : Covered 36 (first4 36) (last4 36) :=
  priceBand36_729.join (priceBand36_2477.join (priceBand36_2671.join (priceBand36_2681.join (priceBand36_3058))))

private theorem priceBand37_773 : Covered 37 773 2708 :=
  certify ⟨100000000,774000000,3780000000,253014023,253014023,4530730952,1249843641,0,1101339,1101339,0⟩
    .whole (by decide +kernel)

private theorem priceBand37_2709 : Covered 37 2709 2887 :=
  certify ⟨100000000,774000000,3780000000,253014023,253014023,4530730952,1271501924,0,1164011,1164011,0⟩
    .whole (by decide +kernel)

private theorem priceBand37_2888 : Covered 37 2888 2923 :=
  certify ⟨100000000,774000000,3780000000,253014023,253014023,4530730952,1251342162,0,1186465,1186465,0⟩
    .whole (by decide +kernel)

private theorem priceBand37_2924 : Covered 37 2924 2936 :=
  certify ⟨100000000,774000000,3780000000,253014023,253014023,4530730952,1240146668,0,1196142,1196142,0⟩
    .whole (by decide +kernel)

private theorem priceBand37_2937 : Covered 37 2937 2941 :=
  certify ⟨100000000,774000000,3780000000,253014023,253014023,4530730952,1235791932,0,1199905,1199905,0⟩
    .whole (by decide +kernel)

private theorem priceBand37_2942 : Covered 37 2942 2943 :=
  certify ⟨100000000,774000000,3780000000,253014023,253014023,4530730952,1234042354,0,1201418,1201418,0⟩
    .whole (by decide +kernel)

private theorem priceBand37_2944 : Covered 37 2944 2944 :=
  certify ⟨100000000,774000000,3780000000,253014023,253014023,4530730952,1233165910,0,1202175,1202175,0⟩
    .whole (by decide +kernel)

private theorem priceBand37_2945 : Covered 37 2945 3372 :=
  certify ⟨100000000,810000000,2970000000,145000000,264031565,4628248747,2360119621,369337,0,487439,0⟩
    (.fixed 15) (by decide +kernel)

private theorem priceBand37_3373 : Covered 37 3373 4998 :=
  certify ⟨100000000,810000000,2970000000,145000000,264031565,4628248747,2060190846,22865862,0,511923,0⟩
    (.fixed 12) (by decide +kernel)

theorem prices37 : Covered 37 (first4 37) (last4 37) :=
  priceBand37_773.join (priceBand37_2709.join (priceBand37_2888.join (priceBand37_2924.join (priceBand37_2937.join (priceBand37_2942.join (priceBand37_2944.join (priceBand37_2945.join (priceBand37_3373))))))))

private theorem priceBand38_819 : Covered 38 819 3005 :=
  certify ⟨100000000,795500000,3885000000,252792670,252792670,4656881291,1332999654,0,1047552,1047552,0⟩
    .whole (by decide +kernel)

private theorem priceBand38_3006 : Covered 38 3006 3230 :=
  certify ⟨100000000,795500000,3885000000,252792670,252792670,4656881291,1326777326,0,1129615,1129615,0⟩
    .whole (by decide +kernel)

private theorem priceBand38_3231 : Covered 38 3231 3241 :=
  certify ⟨100000000,795500000,3885000000,252792670,252792670,4656881291,1339203087,0,1129615,1129615,0⟩
    .whole (by decide +kernel)

private theorem priceBand38_3242 : Covered 38 3242 3242 :=
  certify ⟨100000000,795500000,3885000000,252792670,252792670,4656881291,1340332702,0,1129615,1129615,0⟩
    .whole (by decide +kernel)

private theorem priceBand38_3243 : Covered 38 3243 3488 :=
  certify ⟨100000000,832500000,3052500000,145000000,263455874,4754121252,2382619621,0,0,451870,0⟩
    (.fixed 15) (by decide +kernel)

private theorem priceBand38_3489 : Covered 38 3489 5439 :=
  certify ⟨100000000,832500000,3052500000,145000000,263455874,4754121252,2182661296,21832822,0,474627,0⟩
    (.fixed 13) (by decide +kernel)

theorem prices38 : Covered 38 (first4 38) (last4 38) :=
  priceBand38_819.join (priceBand38_3006.join (priceBand38_3231.join (priceBand38_3242.join (priceBand38_3243.join (priceBand38_3489)))))

private theorem priceBand39_867 : Covered 39 867 3358 :=
  certify ⟨100000000,817000000,3990000000,252583141,252583141,4783048340,1382682181,0,1018684,1018684,0⟩
    .whole (by decide +kernel)

private theorem priceBand39_3359 : Covered 39 3359 3598 :=
  certify ⟨100000000,817000000,3990000000,252583141,252583141,4783048340,1385387554,0,1096728,1096728,0⟩
    .whole (by decide +kernel)

private theorem priceBand39_3599 : Covered 39 3599 3608 :=
  certify ⟨100000000,817000000,3610000000,253400152,253400152,4789835802,1391144759,0,1100613,1100613,0⟩
    .whole (by decide +kernel)

private theorem priceBand39_3609 : Covered 39 3609 5905 :=
  certify ⟨100000000,855000000,3135000000,145000000,262913942,4880043016,2305138126,20867120,0,440855,0⟩
    (.fixed 14) (by decide +kernel)

theorem prices39 : Covered 39 (first4 39) (last4 39) :=
  priceBand39_867.join (priceBand39_3359.join (priceBand39_3599.join (priceBand39_3609)))

private theorem priceBand40_915 : Covered 40 915 3655 :=
  certify ⟨100000000,838500000,3705000000,253179936,253179936,4916008205,1476063915,0,958736,958736,0⟩
    .whole (by decide +kernel)

private theorem priceBand40_3656 : Covered 40 3656 3731 :=
  certify ⟨100000000,838500000,3705000000,253179936,253179936,4916008205,1429516685,0,992737,992737,0⟩
    .whole (by decide +kernel)

private theorem priceBand40_3732 : Covered 40 3732 6397 :=
  certify ⟨100000000,877500000,3217500000,145000000,262402881,5006009766,2427619621,19976422,0,410475,0⟩
    (.fixed 15) (by decide +kernel)

theorem prices40 : Covered 40 (first4 40) (last4 40) :=
  priceBand40_915.join (priceBand40_3656.join (priceBand40_3732))

end Furedi.Small.Four
