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

private theorem priceBand41_965 : Covered 41 965 3952 :=
  certify ⟨100000000,860000000,3800000000,252970903,252970903,5042195179,1554486353,0,901916,901916,0⟩
    .whole (by decide +kernel)

private theorem priceBand41_3953 : Covered 41 3953 6916 :=
  certify ⟨100000000,900000000,3300000000,145000000,261920123,5132017704,2550104606,19148182,0,382964,0⟩
    (.fixed 16) (by decide +kernel)

theorem prices41 : Covered 41 (first4 41) (last4 41) :=
  priceBand41_965.join priceBand41_3953

private theorem priceBand42_1017 : Covered 42 1017 4264 :=
  certify ⟨100000000,881500000,3895000000,252772221,252772221,5168395551,1641511163,0,847605,847605,0⟩
    .whole (by decide +kernel)

private theorem priceBand42_4265 : Covered 42 4265 7462 :=
  certify ⟨100000000,922500000,3382500000,145000000,261463378,5258063454,2572604606,19227362,0,374559,0⟩
    (.fixed 16) (by decide +kernel)

theorem prices42 : Covered 42 (first4 42) (last4 42) :=
  priceBand42_1017.join priceBand42_4265

private theorem priceBand43_1069 : Covered 43 1069 4592 :=
  certify ⟨100000000,903000000,3990000000,252583141,252583141,5294608293,1712620005,0,801699,801699,0⟩
    .whole (by decide +kernel)

private theorem priceBand43_4593 : Covered 43 4593 8036 :=
  certify ⟨100000000,945000000,3465000000,145000000,261030597,5384143999,2595104606,19302123,0,366496,0⟩
    (.fixed 16) (by decide +kernel)

theorem prices43 : Covered 43 (first4 43) (last4 43) :=
  priceBand43_1069.join priceBand43_4593

private theorem priceBand44_1123 : Covered 44 1123 4936 :=
  certify ⟨100000000,924500000,4085000000,252402983,252402983,5420832464,1806365273,0,754429,754429,0⟩
    .whole (by decide +kernel)

private theorem priceBand44_4937 : Covered 44 4937 8638 :=
  certify ⟨100000000,967500000,3547500000,145000000,260619941,5510256639,2717592255,18541704,0,343365,0⟩
    (.fixed 17) (by decide +kernel)

theorem prices44 : Covered 44 (first4 44) (last4 44) :=
  priceBand44_1123.join priceBand44_4937

private theorem priceBand45_1179 : Covered 45 1179 5297 :=
  certify ⟨100000000,946000000,4180000000,252231130,252231130,5547067221,1867782099,0,717210,717210,0⟩
    .whole (by decide +kernel)

private theorem priceBand45_5298 : Covered 45 5298 9270 :=
  certify ⟨100000000,990000000,3630000000,145000000,260229753,5636398929,2740092255,18603396,0,336206,0⟩
    (.fixed 17) (by decide +kernel)

theorem prices45 : Covered 45 (first4 45) (last4 45) :=
  priceBand45_1179.join priceBand45_5298

private theorem priceBand46_1235 : Covered 46 1235 5676 :=
  certify ⟨100000000,967500000,4275000000,252067021,252067021,5673311805,1967030834,0,675959,675959,0⟩
    .whole (by decide +kernel)

private theorem priceBand46_5677 : Covered 46 5677 9933 :=
  certify ⟨100000000,1012500000,3712500000,145000000,259858539,5762568681,2762592255,18663626,0,329359,0⟩
    (.fixed 17) (by decide +kernel)

theorem prices46 : Covered 46 (first4 46) (last4 46) :=
  priceBand46_1235.join priceBand46_5677

private theorem priceBand47_1293 : Covered 47 1293 6072 :=
  certify ⟨100000000,989000000,4370000000,251910144,251910144,5799565522,2023289698,0,645297,645297,0⟩
    .whole (by decide +kernel)

private theorem priceBand47_6073 : Covered 47 6073 10626 :=
  certify ⟨100000000,1035000000,3795000000,145000000,259504948,5888763925,2785092255,18712195,0,322625,0⟩
    (.fixed 17) (by decide +kernel)

theorem prices47 : Covered 47 (first4 47) (last4 47) :=
  priceBand47_1293.join priceBand47_6073

private theorem priceBand48_1353 : Covered 48 1353 6486 :=
  certify ⟨100000000,1010500000,4465000000,251760032,251760032,5925827753,2127535397,0,608896,608896,0⟩
    .whole (by decide +kernel)

private theorem priceBand48_6487 : Covered 48 6487 11350 :=
  certify ⟨100000000,1057500000,3877500000,145000000,259167752,6014982854,2907581971,18021079,0,303727,0⟩
    (.fixed 18) (by decide +kernel)

theorem prices48 : Covered 48 (first4 48) (last4 48) :=
  priceBand48_1353.join priceBand48_6487

private theorem priceBand49_1413 : Covered 49 1413 6918 :=
  certify ⟨100000000,1032000000,4560000000,251616256,251616256,6052097919,2176594072,0,583573,583573,0⟩
    .whole (by decide +kernel)

private theorem priceBand49_6919 : Covered 49 6919 12107 :=
  certify ⟨100000000,1080000000,3960000000,145000000,258845837,6141223851,2930081971,18066182,0,297795,0⟩
    (.fixed 18) (by decide +kernel)

theorem prices49 : Covered 49 (first4 49) (last4 49) :=
  priceBand49_1413.join priceBand49_6919

private theorem priceBand50_1475 : Covered 50 1475 7369 :=
  certify ⟨100000000,1053500000,4655000000,251478424,251478424,6178375508,2284956509,0,551398,551398,0⟩
    .whole (by decide +kernel)

private theorem priceBand50_7370 : Covered 50 7370 12896 :=
  certify ⟨100000000,1102500000,4042500000,145000000,258538185,6267485414,2952581971,18103585,0,291994,0⟩
    (.fixed 18) (by decide +kernel)

theorem prices50 : Covered 50 (first4 50) (last4 50) :=
  priceBand50_1475.join priceBand50_7370

private theorem priceBand51_1539 : Covered 51 1539 7840 :=
  certify ⟨100000000,1075000000,4750000000,251346174,251346174,6304660033,2328726002,0,530408,530408,0⟩
    .whole (by decide +kernel)

private theorem priceBand51_7841 : Covered 51 7841 13720 :=
  certify ⟨100000000,1125000000,4125000000,145000000,258243869,6393766201,2975081971,18637852,0,280122,0⟩
    (.fixed 18) (by decide +kernel)

theorem prices51 : Covered 51 (first4 51) (last4 51) :=
  priceBand51_1539.join priceBand51_7841

private theorem priceBand52_1603 : Covered 52 1603 8330 :=
  certify ⟨100000000,1096500000,4845000000,251219174,251219174,6430951061,2441754070,0,501786,501786,0⟩
    .whole (by decide +kernel)

private theorem priceBand52_8331 : Covered 52 8331 14577 :=
  certify ⟨100000000,1147500000,4207500000,145000000,257962039,6520064966,3097573317,17505223,0,270700,0⟩
    (.fixed 19) (by decide +kernel)

theorem prices52 : Covered 52 (first4 52) (last4 52) :=
  priceBand52_1603.join priceBand52_8331

private theorem priceBand53_1669 : Covered 53 1669 8840 :=
  certify ⟨100000000,1118000000,4940000000,251097118,251097118,6557248198,2479929023,0,484070,484070,0⟩
    .whole (by decide +kernel)

private theorem priceBand53_8841 : Covered 53 8841 15470 :=
  certify ⟨100000000,1170000000,4290000000,145000000,257691918,6646380594,3120073317,17776758,0,262872,0⟩
    (.fixed 19) (by decide +kernel)

theorem prices53 : Covered 53 (first4 53) (last4 53) :=
  priceBand53_1669.join priceBand53_8841

private theorem priceBand54_1737 : Covered 54 1737 9370 :=
  certify ⟨100000000,1139500000,5035000000,250979723,250979723,6683551076,2596537785,0,458494,458494,0⟩
    .whole (by decide +kernel)

private theorem priceBand54_9371 : Covered 54 9371 16398 :=
  certify ⟨100000000,1192500000,4372500000,145000000,257432789,6772712023,3142573317,18708127,0,248096,0⟩
    (.fixed 19) (by decide +kernel)

theorem prices54 : Covered 54 (first4 54) (last4 54) :=
  priceBand54_1737.join priceBand54_9371

private theorem priceBand55_1805 : Covered 55 1805 9921 :=
  certify ⟨100000000,1161000000,5130000000,250866726,250866726,6809859343,2630603605,0,443517,443517,0⟩
    .whole (by decide +kernel)

private theorem priceBand55_9922 : Covered 55 9922 17362 :=
  certify ⟨100000000,1215000000,4455000000,145000000,257183995,6899058308,3165073317,18632487,0,244742,0⟩
    (.fixed 19) (by decide +kernel)

theorem prices55 : Covered 55 (first4 55) (last4 55) :=
  priceBand55_1805.join priceBand55_9922

private theorem priceBand56_1875 : Covered 56 1875 10494 :=
  certify ⟨100000000,1182500000,5225000000,250757884,250757884,6936172683,2751183612,0,420560,420560,0⟩
    .whole (by decide +kernel)

private theorem priceBand56_10495 : Covered 56 10495 18364 :=
  certify ⟨100000000,1237500000,4537500000,145000000,256944929,7025418564,3187573317,19528773,0,231516,0⟩
    (.fixed 19) (by decide +kernel)

theorem prices56 : Covered 56 (first4 56) (last4 56) :=
  priceBand56_1875.join priceBand56_10495

private theorem priceBand57_1947 : Covered 57 1947 11088 :=
  certify ⟨100000000,1204000000,5320000000,250652974,250652974,7062490830,2780251467,0,407872,407872,0⟩
    .whole (by decide +kernel)

private theorem priceBand57_11089 : Covered 57 11089 19404 :=
  certify ⟨100000000,1260000000,4620000000,145000000,256715031,7151791976,3310065967,18781849,0,221245,0⟩
    (.fixed 20) (by decide +kernel)

theorem prices57 : Covered 57 (first4 57) (last4 57) :=
  priceBand57_1947.join priceBand57_11089

private theorem priceBand58_2019 : Covered 58 2019 11704 :=
  certify ⟨100000000,1225500000,5415000000,250551786,250551786,7188813507,2903939227,0,387176,387176,0⟩
    .whole (by decide +kernel)

private theorem priceBand58_11705 : Covered 58 11705 20482 :=
  certify ⟨100000000,1282500000,4702500000,145000000,256493784,7278177805,3332565967,18723615,0,218321,0⟩
    (.fixed 20) (by decide +kernel)

theorem prices58 : Covered 58 (first4 58) (last4 58) :=
  priceBand58_2019.join priceBand58_11705

private theorem priceBand59_2093 : Covered 59 2093 12342 :=
  certify ⟨100000000,1247000000,5510000000,250454124,250454124,7315140448,2929087401,0,376357,376357,0⟩
    .whole (by decide +kernel)

private theorem priceBand59_12343 : Covered 59 12343 21599 :=
  certify ⟨100000000,1305000000,4785000000,145000000,256280708,7404575347,3355065967,19620868,0,206727,0⟩
    (.fixed 20) (by decide +kernel)

theorem prices59 : Covered 59 (first4 59) (last4 59) :=
  priceBand59_2093.join priceBand59_12343

private theorem priceBand60_2169 : Covered 60 2169 13003 :=
  certify ⟨100000000,1268500000,5605000000,250359809,250359809,7441471451,3056727426,0,357588,357588,0⟩
    .whole (by decide +kernel)

private theorem priceBand60_13004 : Covered 60 13004 22756 :=
  certify ⟨100000000,1327500000,4867500000,145000000,256075359,7530983969,3377565967,20368571,0,197006,0⟩
    (.fixed 20) (by decide +kernel)

theorem prices60 : Covered 60 (first4 60) (last4 60) :=
  priceBand60_2169.join priceBand60_13004

end Furedi.Small.Four
