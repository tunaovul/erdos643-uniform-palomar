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

private theorem priceBand101_6405 : Covered 101 6405 64680 :=
  certify ⟨100000000,2150000000,9500000000,248127225,248127225,12622978464,6028634744,0,111544,111544,0⟩
    .whole (by decide +kernel)

private theorem priceBand101_64681 : Covered 101 64681 113190 :=
  certify ⟨100000000,2250000000,8250000000,145000000,251333080,12718982813,6254656815,10120718,0,77852,0⟩
    (.fixed 31) (by decide +kernel)

theorem prices101 : Covered 101 (first4 101) (last4 101) :=
  priceBand101_6405.join priceBand101_64681

private theorem priceBand102_6537 : Covered 102 6537 66660 :=
  certify ⟨100000000,2171500000,9595000000,248095557,248095557,12749383119,6132276847,0,108652,108652,0⟩
    .whole (by decide +kernel)

private theorem priceBand102_66661 : Covered 102 66661 116655 :=
  certify ⟨100000000,2272500000,8332500000,145000000,251267404,12845590365,6282416820,10127767,0,77115,0⟩
    (.fixed 31) (by decide +kernel)

theorem prices102 : Covered 102 (first4 102) (last4 102) :=
  priceBand102_6537.join priceBand102_66661

private theorem priceBand103_6669 : Covered 103 6669 68680 :=
  certify ⟨100000000,2193000000,9690000000,248064515,248064515,12875788512,6174577302,0,106844,106844,0⟩
    .whole (by decide +kernel)

private theorem priceBand103_68681 : Covered 103 68681 120190 :=
  certify ⟨100000000,2295000000,8415000000,145000000,251203066,12972199814,6339156409,10055435,0,75795,0⟩
    (.fixed 31) (by decide +kernel)

theorem prices103 : Covered 103 (first4 103) (last4 103) :=
  priceBand103_6669.join priceBand103_68681

private theorem priceBand104_6803 : Covered 104 6803 70740 :=
  certify ⟨100000000,2214500000,9785000000,248034079,248034079,13002194583,6275038714,0,104176,104176,0⟩
    .whole (by decide +kernel)

private theorem priceBand104_70741 : Covered 104 70741 123795 :=
  certify ⟨100000000,2317500000,8497500000,145000000,251140025,13098811093,6462890834,9846787,0,73484,0⟩
    (.fixed 32) (by decide +kernel)

theorem prices104 : Covered 104 (first4 104) (last4 104) :=
  priceBand104_6803.join priceBand104_70741

private theorem priceBand105_6939 : Covered 105 6939 72841 :=
  certify ⟨100000000,2236000000,9880000000,248004231,248004231,13128601303,6320176799,0,102435,102435,0⟩
    .whole (by decide +kernel)

private theorem priceBand105_72842 : Covered 105 72842 127472 :=
  certify ⟨100000000,2340000000,8580000000,145000000,251078243,13225424163,6489854711,9855628,0,72825,0⟩
    (.fixed 32) (by decide +kernel)

theorem prices105 : Covered 105 (first4 105) (last4 105) :=
  priceBand105_6939.join priceBand105_72842

private theorem priceBand106_7075 : Covered 106 7075 74984 :=
  certify ⟨100000000,2257500000,9975000000,247974956,247974956,13255008696,6417850833,0,99969,99969,0⟩
    .whole (by decide +kernel)

private theorem priceBand106_74985 : Covered 106 74985 131222 :=
  certify ⟨100000000,2362500000,8662500000,145000000,251017681,13352038935,6549854861,9779050,0,71555,0⟩
    (.fixed 32) (by decide +kernel)

theorem prices106 : Covered 106 (first4 106) (last4 106) :=
  priceBand106_7075.join priceBand106_74985

private theorem priceBand107_7213 : Covered 107 7213 77168 :=
  certify ⟨100000000,2279000000,10070000000,247946237,247946237,13381416728,6465864703,0,98294,98294,0⟩
    .whole (by decide +kernel)

private theorem priceBand107_77169 : Covered 107 77169 135044 :=
  certify ⟨100000000,2385000000,8745000000,145000000,250958305,13478655400,6630103768,9653434,0,69953,0⟩
    (.fixed 32) (by decide +kernel)

theorem prices107 : Covered 107 (first4 107) (last4 107) :=
  priceBand107_7213.join priceBand107_77169

private theorem priceBand108_7353 : Covered 108 7353 79394 :=
  certify ⟨100000000,2300500000,10165000000,247918057,247918057,13507825348,6560447580,0,96016,96016,0⟩
    .whole (by decide +kernel)

private theorem priceBand108_79395 : Covered 108 79395 138939 :=
  certify ⟨100000000,2407500000,8827500000,145000000,250900080,13605273495,6697610601,9597368,0,68881,0⟩
    (.fixed 33) (by decide +kernel)

theorem prices108 : Covered 108 (first4 108) (last4 108) :=
  priceBand108_7353.join priceBand108_79395

private theorem priceBand109_7493 : Covered 109 7493 81662 :=
  certify ⟨100000000,2322000000,10260000000,247890403,247890403,13634234588,6611250243,0,94399,94399,0⟩
    .whole (by decide +kernel)

private theorem priceBand109_81663 : Covered 109 81663 142909 :=
  certify ⟨100000000,2430000000,8910000000,145000000,250842972,13731893154,6760656969,9517391,0,67660,0⟩
    (.fixed 33) (by decide +kernel)

theorem prices109 : Covered 109 (first4 109) (last4 109) :=
  priceBand109_7493.join priceBand109_81663

private theorem priceBand110_7635 : Covered 110 7635 83973 :=
  certify ⟨100000000,2343500000,10355000000,247863258,247863258,13760644374,6703146882,0,92287,92287,0⟩
    .whole (by decide +kernel)

private theorem priceBand110_83974 : Covered 110 83974 146953 :=
  certify ⟨100000000,2452500000,8992500000,145000000,250786950,13858514353,6837826291,9405514,0,66237,0⟩
    (.fixed 33) (by decide +kernel)

theorem prices110 : Covered 110 (first4 110) (last4 110) :=
  priceBand110_7635.join priceBand110_83974

private theorem priceBand111_7779 : Covered 111 7779 86328 :=
  certify ⟨100000000,2365000000,10450000000,247836611,247836611,13887054759,6756728533,0,90731,90731,0⟩
    .whole (by decide +kernel)

private theorem priceBand111_86329 : Covered 111 86329 151074 :=
  certify ⟨100000000,2475000000,9075000000,145000000,250731984,13985137063,6865479378,9412518,0,65669,0⟩
    (.fixed 33) (by decide +kernel)

theorem prices111 : Covered 111 (first4 111) (last4 111) :=
  priceBand111_7779.join priceBand111_86329

private theorem priceBand112_7923 : Covered 112 7923 88726 :=
  certify ⟨100000000,2386500000,10545000000,247810446,247810446,14013465669,6845754299,0,88774,88774,0⟩
    .whole (by decide +kernel)

private theorem priceBand112_88727 : Covered 112 88727 155270 :=
  certify ⟨100000000,2497500000,9157500000,145000000,250678042,14111761185,6971540753,9269504,0,64075,0⟩
    (.fixed 34) (by decide +kernel)

theorem prices112 : Covered 112 (first4 112) (last4 112) :=
  priceBand112_7923.join priceBand112_88727

private theorem priceBand113_8069 : Covered 113 8069 91168 :=
  certify ⟨100000000,2408000000,10640000000,247784751,247784751,14139877112,6901922463,0,87273,87273,0⟩
    .whole (by decide +kernel)

private theorem priceBand113_91169 : Covered 113 91169 159544 :=
  certify ⟨100000000,2520000000,9240000000,145000000,250625098,14238386736,7045747174,9170069,0,62809,0⟩
    (.fixed 34) (by decide +kernel)

theorem prices113 : Covered 113 (first4 113) (last4 113) :=
  priceBand113_8069.join priceBand113_91169

private theorem priceBand114_8217 : Covered 114 8217 93654 :=
  certify ⟨100000000,2429500000,10735000000,247759513,247759513,14266289064,6988145506,0,85457,85457,0⟩
    .whole (by decide +kernel)

private theorem priceBand114_93655 : Covered 114 93655 163895 :=
  certify ⟨100000000,2542500000,9322500000,145000000,250573124,14365013663,7073486489,9176597,0,62285,0⟩
    (.fixed 34) (by decide +kernel)

theorem prices114 : Covered 114 (first4 114) (last4 114) :=
  priceBand114_8217.join priceBand114_93655

private theorem priceBand115_8365 : Covered 115 8365 96185 :=
  certify ⟨100000000,2451000000,10830000000,247734721,247734721,14392701537,7047226133,0,84007,84007,0⟩
    .whole (by decide +kernel)

private theorem priceBand115_96186 : Covered 115 96186 168324 :=
  certify ⟨100000000,2565000000,9405000000,145000000,250522092,14491641889,7182523971,9033998,0,60767,0⟩
    (.fixed 35) (by decide +kernel)

theorem prices115 : Covered 115 (first4 115) (last4 115) :=
  priceBand115_8365.join priceBand115_96186

private theorem priceBand116_8515 : Covered 116 8515 98762 :=
  certify ⟨100000000,2472500000,10925000000,247710362,247710362,14519114485,7130663551,0,82323,82323,0⟩
    .whole (by decide +kernel)

private theorem priceBand116_98763 : Covered 116 98763 172833 :=
  certify ⟨100000000,2587500000,9487500000,145000000,250471979,14618271439,7253677972,8946151,0,59642,0⟩
    (.fixed 35) (by decide +kernel)

theorem prices116 : Covered 116 (first4 116) (last4 116) :=
  priceBand116_8515.join priceBand116_98763

private theorem priceBand117_8667 : Covered 117 8667 101384 :=
  certify ⟨100000000,2494000000,11020000000,247686425,247686425,14645527901,7192247463,0,80924,80924,0⟩
    .whole (by decide +kernel)

private theorem priceBand117_101385 : Covered 117 101385 177422 :=
  certify ⟨100000000,2610000000,9570000000,145000000,250422759,14744902241,7281504277,8952374,0,59157,0⟩
    (.fixed 35) (by decide +kernel)

theorem prices117 : Covered 117 (first4 117) (last4 117) :=
  priceBand117_8667.join priceBand117_101385

private theorem priceBand118_8819 : Covered 118 8819 104052 :=
  certify ⟨100000000,2515500000,11115000000,247662900,247662900,14771941797,7273088720,0,79357,79357,0⟩
    .whole (by decide +kernel)

private theorem priceBand118_104053 : Covered 118 104053 182091 :=
  certify ⟨100000000,2632500000,9652500000,145000000,250374409,14871534280,7354390766,8863286,0,58057,0⟩
    (.fixed 35) (by decide +kernel)

theorem prices118 : Covered 118 (first4 118) (last4 118) :=
  priceBand118_8819.join priceBand118_104053

private theorem priceBand119_8973 : Covered 119 8973 106766 :=
  certify ⟨100000000,2537000000,11210000000,247639776,247639776,14898356146,7337378864,0,78005,78005,0⟩
    .whole (by decide +kernel)

private theorem priceBand119_106767 : Covered 119 106767 186841 :=
  certify ⟨100000000,2655000000,9735000000,145000000,250326905,14998167493,7461703396,8732771,0,56707,0⟩
    (.fixed 36) (by decide +kernel)

theorem prices119 : Covered 119 (first4 119) (last4 119) :=
  priceBand119_8973.join priceBand119_106767

private theorem priceBand120_9129 : Covered 120 9129 109527 :=
  certify ⟨100000000,2558500000,11305000000,247617042,247617042,15024770916,7415395403,0,76549,76549,0⟩
    .whole (by decide +kernel)

private theorem priceBand120_109528 : Covered 120 109528 191673 :=
  certify ⟨100000000,2677500000,9817500000,145000000,250280226,15124801877,7489685857,8738682,0,56258,0⟩
    (.fixed 36) (by decide +kernel)

theorem prices120 : Covered 120 (first4 120) (last4 120) :=
  priceBand120_9129.join priceBand120_109528

end Furedi.Small.Four
