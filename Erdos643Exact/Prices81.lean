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

private theorem priceBand81_4059 : Covered 81 4059 32864 :=
  certify ⟨100000000,1720000000,7600000000,248928147,248928147,10095077199,4561474603,0,182177,182177,0⟩
    .whole (by decide +kernel)

private theorem priceBand81_32865 : Covered 81 32865 57512 :=
  certify ⟨100000000,1800000000,6600000000,145000000,253008652,10187344501,4921835200,12329863,0,119322,0⟩
    (.fixed 26) (by decide +kernel)

theorem prices81 : Covered 81 (first4 81) (last4 81) :=
  priceBand81_4059.join priceBand81_32865

private theorem priceBand82_4163 : Covered 82 4163 34128 :=
  certify ⟨100000000,1741500000,7695000000,248878634,248878634,10221461340,4697698058,0,175236,175236,0⟩
    .whole (by decide +kernel)

private theorem priceBand82_34129 : Covered 82 34129 59724 :=
  certify ⟨100000000,1822500000,6682500000,145000000,252904250,10313897168,4956228261,12307170,0,117585,0⟩
    (.fixed 26) (by decide +kernel)

theorem prices82 : Covered 82 (first4 82) (last4 82) :=
  priceBand82_4163.join priceBand82_34129

private theorem priceBand83_4269 : Covered 83 4269 35424 :=
  certify ⟨100000000,1763000000,7790000000,248830338,248830338,10347846895,4709315192,0,172454,172454,0⟩
    .whole (by decide +kernel)

private theorem priceBand83_35425 : Covered 83 35425 61992 :=
  certify ⟨100000000,1845000000,6765000000,145000000,252802519,10440453631,5038794918,12093380,0,114089,0⟩
    (.fixed 26) (by decide +kernel)

theorem prices83 : Covered 83 (first4 83) (last4 83) :=
  priceBand83_4269.join priceBand83_35425

private theorem priceBand84_4377 : Covered 84 4377 36752 :=
  certify ⟨100000000,1784500000,7885000000,248783214,248783214,10474233798,4842364569,0,166132,166132,0⟩
    .whole (by decide +kernel)

private theorem priceBand84_36753 : Covered 84 36753 64316 :=
  certify ⟨100000000,1867500000,6847500000,145000000,252703357,10567013732,5127582907,11930220,0,111152,0⟩
    (.fixed 27) (by decide +kernel)

theorem prices84 : Covered 84 (first4 84) (last4 84) :=
  priceBand84_4377.join priceBand84_36753

private theorem priceBand85_4485 : Covered 85 4485 38113 :=
  certify ⟨100000000,1806000000,7980000000,248737221,248737221,10600622020,4856540426,0,163491,163491,0⟩
    .whole (by decide +kernel)

private theorem priceBand85_38114 : Covered 85 38114 66698 :=
  certify ⟨100000000,1890000000,6930000000,145000000,252606668,10693577336,5165049228,11897695,0,109488,0⟩
    (.fixed 27) (by decide +kernel)

theorem prices85 : Covered 85 (first4 85) (last4 85) :=
  priceBand85_4485.join priceBand85_38114

private theorem priceBand86_4595 : Covered 86 4595 39508 :=
  certify ⟨100000000,1827500000,8075000000,248692318,248692318,10727011498,4986354342,0,157728,157728,0⟩
    .whole (by decide +kernel)

private theorem priceBand86_39509 : Covered 86 39509 69139 :=
  certify ⟨100000000,1912500000,7012500000,145000000,252512362,10820144337,5247876289,11697344,0,106340,0⟩
    (.fixed 27) (by decide +kernel)

theorem prices86 : Covered 86 (first4 86) (last4 86) :=
  priceBand86_4595.join priceBand86_39509

private theorem priceBand87_4707 : Covered 87 4707 40936 :=
  certify ⟨100000000,1849000000,8170000000,248648467,248648467,10853402193,5003853935,0,155210,155210,0⟩
    .whole (by decide +kernel)

private theorem priceBand87_40937 : Covered 87 40937 71638 :=
  certify ⟨100000000,1935000000,7095000000,145000000,252420351,10946714594,5289422176,11652798,0,104666,0⟩
    (.fixed 27) (by decide +kernel)

theorem prices87 : Covered 87 (first4 87) (last4 87) :=
  priceBand87_4707.join priceBand87_40937

private theorem priceBand88_4819 : Covered 88 4819 42398 :=
  certify ⟨100000000,1870500000,8265000000,248605631,248605631,10979794052,5129889212,0,149956,149956,0⟩
    .whole (by decide +kernel)

private theorem priceBand88_42399 : Covered 88 42399 74196 :=
  certify ⟨100000000,1957500000,7177500000,145000000,252330552,11073287984,5374067219,11515492,0,102209,0⟩
    (.fixed 28) (by decide +kernel)

theorem prices88 : Covered 88 (first4 88) (last4 88) :=
  priceBand88_4819.join priceBand88_42399

private theorem priceBand89_4933 : Covered 89 4933 43894 :=
  certify ⟨100000000,1892000000,8360000000,248563776,248563776,11106187050,5150643764,0,147543,147543,0⟩
    .whole (by decide +kernel)

private theorem priceBand89_43895 : Covered 89 43895 76815 :=
  certify ⟨100000000,1980000000,7260000000,145000000,252242886,11199864392,5457206644,11326002,0,99351,0⟩
    (.fixed 28) (by decide +kernel)

theorem prices89 : Covered 89 (first4 89) (last4 89) :=
  priceBand89_4933.join priceBand89_43895

private theorem priceBand90_5049 : Covered 90 5049 45425 :=
  certify ⟨100000000,1913500000,8455000000,248522868,248522868,11232581133,5273282786,0,142738,142738,0⟩
    .whole (by decide +kernel)

private theorem priceBand90_45426 : Covered 90 45426 79494 :=
  certify ⟨100000000,2002500000,7342500000,145000000,252157279,11326443732,5495966336,11294246,0,97927,0⟩
    (.fixed 28) (by decide +kernel)

theorem prices90 : Covered 90 (first4 90) (last4 90) :=
  priceBand90_5049.join priceBand90_45426

private theorem priceBand91_5165 : Covered 91 5165 46992 :=
  certify ⟨100000000,1935000000,8550000000,248482876,248482876,11358976280,5297538071,0,140429,140429,0⟩
    .whole (by decide +kernel)

private theorem priceBand91_46993 : Covered 91 46993 82236 :=
  certify ⟨100000000,2025000000,7425000000,145000000,252073658,11453025876,5539939109,11245450,0,96390,0⟩
    (.fixed 28) (by decide +kernel)

theorem prices91 : Covered 91 (first4 91) (last4 91) :=
  priceBand91_5165.join priceBand91_46993

private theorem priceBand92_5283 : Covered 92 5283 48594 :=
  certify ⟨100000000,1956500000,8645000000,248443769,248443769,11485372443,5416740890,0,136035,136035,0⟩
    .whole (by decide +kernel)

private theorem priceBand92_48595 : Covered 92 48595 85039 :=
  certify ⟨100000000,2047500000,7507500000,145000000,251991955,11579610734,5666735653,10977576,0,93031,0⟩
    (.fixed 29) (by decide +kernel)

theorem prices92 : Covered 92 (first4 92) (last4 92) :=
  priceBand92_5283.join priceBand92_48595

private theorem priceBand93_5403 : Covered 93 5403 50232 :=
  certify ⟨100000000,1978000000,8740000000,248405518,248405518,11611769588,5443950644,0,133819,133819,0⟩
    .whole (by decide +kernel)

private theorem priceBand93_50233 : Covered 93 50233 87906 :=
  certify ⟨100000000,2070000000,7590000000,145000000,251912106,11706198238,5702722341,10957451,0,91823,0⟩
    (.fixed 29) (by decide +kernel)

theorem prices93 : Covered 93 (first4 93) (last4 93) :=
  priceBand93_5403.join priceBand93_50233

private theorem priceBand94_5523 : Covered 94 5523 51906 :=
  certify ⟨100000000,1999500000,8835000000,248368095,248368095,11738167679,5560114881,0,129783,129783,0⟩
    .whole (by decide +kernel)

private theorem priceBand94_51907 : Covered 94 51907 90836 :=
  certify ⟨100000000,2092500000,7672500000,145000000,251834047,11832788267,5749813178,10901523,0,90345,0⟩
    (.fixed 29) (by decide +kernel)

theorem prices94 : Covered 94 (first4 94) (last4 94) :=
  priceBand94_5523.join priceBand94_51907

private theorem priceBand95_5645 : Covered 95 5645 53617 :=
  certify ⟨100000000,2021000000,8930000000,248331474,248331474,11864566697,5590505580,0,127660,127660,0⟩
    .whole (by decide +kernel)

private theorem priceBand95_53618 : Covered 95 53618 93830 :=
  certify ⟨100000000,2115000000,7755000000,145000000,251757719,11959380745,5834132216,10730757,0,87958,0⟩
    (.fixed 29) (by decide +kernel)

theorem prices95 : Covered 95 (first4 95) (last4 95) :=
  priceBand95_5645.join priceBand95_53618

private theorem priceBand96_5769 : Covered 96 5769 55366 :=
  certify ⟨100000000,2042500000,9025000000,248295628,248295628,11990966579,5703286684,0,123959,123959,0⟩
    .whole (by decide +kernel)

private theorem priceBand96_55367 : Covered 96 55367 96890 :=
  certify ⟨100000000,2137500000,7837500000,145000000,251683065,12085975592,5909625018,10640053,0,86271,0⟩
    (.fixed 30) (by decide +kernel)

theorem prices96 : Covered 96 (first4 96) (last4 96) :=
  priceBand96_5769.join priceBand96_55367

private theorem priceBand97_5893 : Covered 97 5893 57152 :=
  certify ⟨100000000,2064000000,9120000000,248260535,248260535,12117367349,5736588357,0,121922,121922,0⟩
    .whole (by decide +kernel)

private theorem priceBand97_57153 : Covered 97 57153 100016 :=
  certify ⟨100000000,2160000000,7920000000,145000000,251610031,12212572741,5959822892,10578430,0,84854,0⟩
    (.fixed 30) (by decide +kernel)

theorem prices97 : Covered 97 (first4 97) (last4 97) :=
  priceBand97_5893.join priceBand97_57153

private theorem priceBand98_6019 : Covered 98 6019 58976 :=
  certify ⟨100000000,2085500000,9215000000,248226170,248226170,12243768943,5846364190,0,118515,118515,0⟩
    .whole (by decide +kernel)

private theorem priceBand98_58977 : Covered 98 58977 103208 :=
  certify ⟨100000000,2182500000,8002500000,145000000,251538564,12339172098,6044312548,10417044,0,82675,0⟩
    (.fixed 30) (by decide +kernel)

theorem prices98 : Covered 98 (first4 98) (last4 98) :=
  priceBand98_6019.join priceBand98_58977

private theorem priceBand99_6147 : Covered 99 6147 60838 :=
  certify ⟨100000000,2107000000,9310000000,248192511,248192511,12370171347,5882817797,0,116558,116558,0⟩
    .whole (by decide +kernel)

private theorem priceBand99_60839 : Covered 99 60839 106467 :=
  certify ⟨100000000,2205000000,8085000000,145000000,251468615,12465773614,6074962335,10415479,0,81797,0⟩
    (.fixed 30) (by decide +kernel)

theorem prices99 : Covered 99 (first4 99) (last4 99) :=
  priceBand99_6147.join priceBand99_60839

private theorem priceBand100_6275 : Covered 100 6275 62739 :=
  certify ⟨100000000,2128500000,9405000000,248159536,248159536,12496574524,5989294687,0,113425,113425,0⟩
    .whole (by decide +kernel)

private theorem priceBand100_62740 : Covered 100 62740 109794 :=
  certify ⟨100000000,2227500000,8167500000,145000000,251400136,12592377215,6169994555,10273720,0,79848,0⟩
    (.fixed 31) (by decide +kernel)

theorem prices100 : Covered 100 (first4 100) (last4 100) :=
  priceBand100_6275.join priceBand100_62740

end Furedi.Small.Four
