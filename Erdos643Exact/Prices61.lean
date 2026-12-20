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

private theorem priceBand61_2245 : Covered 61 2245 13688 :=
  certify ⟨100000000,1290000000,5700000000,250268670,250268670,7567806277,3077273165,0,348347,348347,0⟩
    .whole (by decide +kernel)

private theorem priceBand61_13689 : Covered 61 13689 23954 :=
  certify ⟨100000000,1350000000,4950000000,145000000,255877323,7657403060,3500059669,18808806,0,195957,0⟩
    (.fixed 21) (by decide +kernel)

theorem prices61 : Covered 61 (first4 61) (last4 61) :=
  priceBand61_2245.join priceBand61_13689

private theorem priceBand62_2323 : Covered 62 2323 14396 :=
  certify ⟨100000000,1311500000,5795000000,250180551,250180551,7694144750,3207918191,0,331307,331307,0⟩
    .whole (by decide +kernel)

private theorem priceBand62_14397 : Covered 62 14397 25193 :=
  certify ⟨100000000,1372500000,5032500000,145000000,255686216,7783832065,3522559669,19710652,0,185683,0⟩
    (.fixed 21) (by decide +kernel)

theorem prices62 : Covered 62 (first4 62) (last4 62) :=
  priceBand62_2323.join priceBand62_14397

private theorem priceBand63_2403 : Covered 63 2403 15128 :=
  certify ⟨100000000,1333000000,5890000000,250095303,250095303,7820486666,3225255316,0,323335,323335,0⟩
    .whole (by decide +kernel)

private theorem priceBand63_15129 : Covered 63 15129 26474 :=
  certify ⟨100000000,1395000000,5115000000,145000000,255501682,7910270488,3545059670,20377008,0,177763,0⟩
    (.fixed 21) (by decide +kernel)

theorem prices63 : Covered 63 (first4 63) (last4 63) :=
  priceBand63_2403.join priceBand63_15129

private theorem priceBand64_2483 : Covered 64 2483 15884 :=
  certify ⟨100000000,1354500000,5985000000,250012788,250012788,7946831853,3359348847,0,307761,307761,0⟩
    .whole (by decide +kernel)

private theorem priceBand64_15885 : Covered 64 15885 27797 :=
  certify ⟨100000000,1417500000,5197500000,145000000,255323385,8036717813,3567559669,20329685,0,175602,0⟩
    (.fixed 21) (by decide +kernel)

theorem prices64 : Covered 64 (first4 64) (last4 64) :=
  priceBand64_2483.join priceBand64_15885

private theorem priceBand65_2565 : Covered 65 2565 16665 :=
  certify ⟨100000000,1376000000,6080000000,249932877,249932877,8073180153,3372459640,0,300904,300904,0⟩
    .whole (by decide +kernel)

private theorem priceBand65_16666 : Covered 65 16666 29164 :=
  certify ⟨100000000,1440000000,5280000000,145000000,255151016,8163173622,3690054233,19797414,0,167674,0⟩
    (.fixed 22) (by decide +kernel)

theorem prices65 : Covered 65 (first4 65) (last4 65) :=
  priceBand65_2565.join priceBand65_16666

private theorem priceBand66_2649 : Covered 66 2649 17472 :=
  certify ⟨100000000,1397500000,6175000000,249855449,249855449,8199531420,3509392497,0,286684,286684,0⟩
    .whole (by decide +kernel)

private theorem priceBand66_17473 : Covered 66 17473 30576 :=
  certify ⟨100000000,1462500000,5362500000,145000000,254984284,8289637492,3712554233,20387830,0,161200,0⟩
    (.fixed 22) (by decide +kernel)

theorem prices66 : Covered 66 (first4 66) (last4 66) :=
  priceBand66_2649.join priceBand66_17473

private theorem priceBand67_2733 : Covered 67 2733 18304 :=
  certify ⟨100000000,1419000000,6270000000,249780390,249780390,8325885512,3519391375,0,280754,280754,0⟩
    .whole (by decide +kernel)

private theorem priceBand67_18305 : Covered 67 18305 32032 :=
  certify ⟨100000000,1485000000,5445000000,145000000,254822915,8416109006,3735054233,20353197,0,159291,0⟩
    (.fixed 22) (by decide +kernel)

theorem prices67 : Covered 67 (first4 67) (last4 67) :=
  priceBand67_2733.join priceBand67_18305

private theorem priceBand68_2819 : Covered 68 2819 19162 :=
  certify ⟨100000000,1440500000,6365000000,249707592,249707592,8452242282,3659537443,0,267690,267690,0⟩
    .whole (by decide +kernel)

private theorem priceBand68_19163 : Covered 68 19163 33533 :=
  certify ⟨100000000,1507500000,5527500000,145000000,254666656,8542587822,3757554234,21251964,0,151117,0⟩
    (.fixed 22) (by decide +kernel)

theorem prices68 : Covered 68 (first4 68) (last4 68) :=
  priceBand68_2819.join priceBand68_19163

private theorem priceBand69_2907 : Covered 69 2907 20046 :=
  certify ⟨100000000,1462000000,6460000000,249636956,249636956,8578601630,3668879367,0,262370,262370,0⟩
    .whole (by decide +kernel)

private theorem priceBand69_20047 : Covered 69 20047 35081 :=
  certify ⟨100000000,1530000000,5610000000,145000000,254515267,8669073582,3880049509,20404558,0,146800,0⟩
    (.fixed 23) (by decide +kernel)

theorem prices69 : Covered 69 (first4 69) (last4 69) :=
  priceBand69_2907.join priceBand69_20047

private theorem priceBand70_2995 : Covered 70 2995 20957 :=
  certify ⟨100000000,1483500000,6555000000,249568386,249568386,8704963422,3808728508,0,250511,250511,0⟩
    .whole (by decide +kernel)

private theorem priceBand70_20958 : Covered 70 20958 36675 :=
  certify ⟨100000000,1552500000,5692500000,145000000,254368525,8795565982,3902549508,20388266,0,145047,0⟩
    (.fixed 23) (by decide +kernel)

theorem prices70 : Covered 70 (first4 70) (last4 70) :=
  priceBand70_2995.join priceBand70_20958

private theorem priceBand71_3085 : Covered 71 3085 21896 :=
  certify ⟨100000000,1505000000,6650000000,249501792,249501792,8831327538,3818863875,0,245710,245710,0⟩
    .whole (by decide +kernel)

private theorem priceBand71_21897 : Covered 71 21897 38318 :=
  certify ⟨100000000,1575000000,5775000000,145000000,254226218,8922064701,3925049508,21278720,0,137761,0⟩
    (.fixed 23) (by decide +kernel)

theorem prices71 : Covered 71 (first4 71) (last4 71) :=
  priceBand71_3085.join priceBand71_21897

private theorem priceBand72_3177 : Covered 72 3177 22862 :=
  certify ⟨100000000,1526500000,6745000000,249437091,249437091,8957693894,3957982047,0,234938,234938,0⟩
    .whole (by decide +kernel)

private theorem priceBand72_22863 : Covered 72 22863 40008 :=
  certify ⟨100000000,1597500000,5857500000,145000000,254088148,9048569455,3947549508,21734785,0,133358,0⟩
    (.fixed 23) (by decide +kernel)

theorem prices72 : Covered 72 (first4 72) (last4 72) :=
  priceBand72_3177.join priceBand72_22863

private theorem priceBand73_3269 : Covered 73 3269 23856 :=
  certify ⟨100000000,1548000000,6840000000,249374203,249374203,9084062384,3967881687,0,230594,230594,0⟩
    .whole (by decide +kernel)

private theorem priceBand73_23857 : Covered 73 23857 41748 :=
  certify ⟨100000000,1620000000,5940000000,145000000,253954129,9175079985,4379188769,13579961,0,146547,0⟩
    (.fixed 24) (by decide +kernel)

theorem prices73 : Covered 73 (first4 73) (last4 73) :=
  priceBand73_3269.join priceBand73_23857

private theorem priceBand74_3363 : Covered 74 3363 24878 :=
  certify ⟨100000000,1569500000,6935000000,249313053,249313053,9210432921,4106382524,0,220773,220773,0⟩
    .whole (by decide +kernel)

private theorem priceBand74_24879 : Covered 74 24879 43537 :=
  certify ⟨100000000,1642500000,6022500000,145000000,253823985,9301596035,4092545376,21305752,0,126094,0⟩
    (.fixed 24) (by decide +kernel)

theorem prices74 : Covered 74 (first4 74) (last4 74) :=
  priceBand74_3363.join priceBand74_24879

private theorem priceBand75_3459 : Covered 75 3459 25929 :=
  certify ⟨100000000,1591000000,7030000000,249253570,249253570,9336805417,4117069180,0,216812,216812,0⟩
    .whole (by decide +kernel)

private theorem priceBand75_25930 : Covered 75 25930 45376 :=
  certify ⟨100000000,1665000000,6105000000,145000000,253697550,9428117361,4115045377,21700360,0,122465,0⟩
    (.fixed 24) (by decide +kernel)

theorem prices75 : Covered 75 (first4 75) (last4 75) :=
  priceBand75_3459.join priceBand75_25930

private theorem priceBand76_3555 : Covered 76 3555 27010 :=
  certify ⟨100000000,1612500000,7125000000,249195687,249195687,9463179795,4254833135,0,207860,207860,0⟩
    .whole (by decide +kernel)

private theorem priceBand76_27011 : Covered 76 27011 47267 :=
  certify ⟨100000000,1687500000,6187500000,145000000,253574668,9554643747,4539594631,13213652,0,136693,0⟩
    (.fixed 24) (by decide +kernel)

theorem prices76 : Covered 76 (first4 76) (last4 76) :=
  priceBand76_3555.join priceBand76_27011

private theorem priceBand77_3653 : Covered 77 3653 28120 :=
  certify ⟨100000000,1634000000,7220000000,249139339,249139339,9589555955,4265333644,0,204252,204252,0⟩
    .whole (by decide +kernel)

private theorem priceBand77_28121 : Covered 77 28121 49210 :=
  certify ⟨100000000,1710000000,6270000000,145000000,253455191,9681174975,4260041741,21332704,0,115836,0⟩
    (.fixed 25) (by decide +kernel)

theorem prices77 : Covered 77 (first4 77) (last4 77) :=
  priceBand77_3653.join priceBand77_28121

private theorem priceBand78_3753 : Covered 78 3753 29260 :=
  certify ⟨100000000,1655500000,7315000000,249084467,249084467,9715933847,4402579738,0,196044,196044,0⟩
    .whole (by decide +kernel)

private theorem priceBand78_29261 : Covered 78 29261 51205 :=
  certify ⟨100000000,1732500000,6352500000,145000000,253338980,9807710857,4282541740,21674113,0,112833,0⟩
    (.fixed 25) (by decide +kernel)

theorem prices78 : Covered 78 (first4 78) (last4 78) :=
  priceBand78_3753.join priceBand78_29261

private theorem priceBand79_3853 : Covered 79 3853 30430 :=
  certify ⟨100000000,1677000000,7410000000,249031014,249031014,9842313405,4413791025,0,192734,192734,0⟩
    .whole (by decide +kernel)

private theorem priceBand79_30431 : Covered 79 30431 53253 :=
  certify ⟨100000000,1755000000,6435000000,145000000,253225902,9934251188,4747749902,12744438,0,126601,0⟩
    (.fixed 25) (by decide +kernel)

theorem prices79 : Covered 79 (first4 79) (last4 79) :=
  priceBand79_3853.join priceBand79_30431

private theorem priceBand80_3955 : Covered 80 3955 31631 :=
  certify ⟨100000000,1698500000,7505000000,248978924,248978924,9968694534,4550508770,0,185193,185193,0⟩
    .whole (by decide +kernel)

private theorem priceBand80_31632 : Covered 80 31632 55355 :=
  certify ⟨100000000,1777500000,6517500000,145000000,253115832,10060795789,4829996287,12516517,0,122711,0⟩
    (.fixed 25) (by decide +kernel)

theorem prices80 : Covered 80 (first4 80) (last4 80) :=
  priceBand80_3955.join priceBand80_31632

end Furedi.Small.Four
