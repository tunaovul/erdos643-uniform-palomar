module

public import Erdos643Exact.SeedTest

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lower bound for the number of missing traces in a putative exception. -/

@[expose] public section

open Finset
namespace Furedi.Small
open Spectral
variable {V : Type*} [DecidableEq V] {X : Finset V} {F : Finset (Finset V)}
    {x : V} {k n h : ℕ}

open Local Columns
variable {H : Finset (Finset V)} {A B C D E I T U W : Finset V} {r i b : ℕ}

variable {Y : Finset V} {a y z : V}

namespace Four
variable {p q j : V}

variable {G : Finset (Finset V)} {w u : ℕ}

def nearMin : ℕ → ℕ
  | 24 => 481
  | 25 => 610
  | 26 => 690
  | 27 => 774
  | 28 => 864
  | 29 => 1049
  | 30 => 1163
  | 31 => 1282
  | 32 => 1408
  | n => (3*fastChoose (n-1) 3+9)/10

set_option maxRecDepth 2048
set_option maxHeartbeats 800000
private theorem seed24 : seedTest 24 2 (nearMin 24) = true := by decide +kernel
private theorem seed25 : seedTest 25 3 (nearMin 25) = true := by decide +kernel
private theorem seed26 : seedTest 26 3 (nearMin 26) = true := by decide +kernel
private theorem seed27 : seedTest 27 3 (nearMin 27) = true := by decide +kernel
private theorem seed28 : seedTest 28 3 (nearMin 28) = true := by decide +kernel
private theorem seed29 : seedTest 29 4 (nearMin 29) = true := by decide +kernel
private theorem seed30 : seedTest 30 4 (nearMin 30) = true := by decide +kernel
private theorem seed31 : seedTest 31 4 (nearMin 31) = true := by decide +kernel
private theorem seed32 : seedTest 32 4 (nearMin 32) = true := by decide +kernel
private theorem seed33 : seedTest 33 4 (nearMin 33) = true := by decide +kernel
private theorem seed34 : seedTest 34 4 (nearMin 34) = true := by decide +kernel
private theorem seed35 : seedTest 35 4 (nearMin 35) = true := by decide +kernel
private theorem seed36 : seedTest 36 4 (nearMin 36) = true := by decide +kernel
private theorem seed37 : seedTest 37 5 (nearMin 37) = true := by decide +kernel
private theorem seed38 : seedTest 38 5 (nearMin 38) = true := by decide +kernel
private theorem seed39 : seedTest 39 5 (nearMin 39) = true := by decide +kernel
private theorem seed40 : seedTest 40 5 (nearMin 40) = true := by decide +kernel
private theorem seed41 : seedTest 41 5 (nearMin 41) = true := by decide +kernel
private theorem seed42 : seedTest 42 5 (nearMin 42) = true := by decide +kernel
private theorem seed43 : seedTest 43 5 (nearMin 43) = true := by decide +kernel
private theorem seed44 : seedTest 44 5 (nearMin 44) = true := by decide +kernel
private theorem seed45 : seedTest 45 6 (nearMin 45) = true := by decide +kernel
private theorem seed46 : seedTest 46 6 (nearMin 46) = true := by decide +kernel
private theorem seed47 : seedTest 47 6 (nearMin 47) = true := by decide +kernel
private theorem seed48 : seedTest 48 6 (nearMin 48) = true := by decide +kernel
private theorem seed49 : seedTest 49 6 (nearMin 49) = true := by decide +kernel
private theorem seed50 : seedTest 50 6 (nearMin 50) = true := by decide +kernel
private theorem seed51 : seedTest 51 6 (nearMin 51) = true := by decide +kernel
private theorem seed52 : seedTest 52 6 (nearMin 52) = true := by decide +kernel
private theorem seed53 : seedTest 53 7 (nearMin 53) = true := by decide +kernel
private theorem seed54 : seedTest 54 7 (nearMin 54) = true := by decide +kernel
private theorem seed55 : seedTest 55 7 (nearMin 55) = true := by decide +kernel
private theorem seed56 : seedTest 56 7 (nearMin 56) = true := by decide +kernel
private theorem seed57 : seedTest 57 7 (nearMin 57) = true := by decide +kernel
private theorem seed58 : seedTest 58 7 (nearMin 58) = true := by decide +kernel
private theorem seed59 : seedTest 59 7 (nearMin 59) = true := by decide +kernel
private theorem seed60 : seedTest 60 7 (nearMin 60) = true := by decide +kernel
private theorem seed61 : seedTest 61 8 (nearMin 61) = true := by decide +kernel
private theorem seed62 : seedTest 62 8 (nearMin 62) = true := by decide +kernel
private theorem seed63 : seedTest 63 8 (nearMin 63) = true := by decide +kernel
private theorem seed64 : seedTest 64 8 (nearMin 64) = true := by decide +kernel
private theorem seed65 : seedTest 65 8 (nearMin 65) = true := by decide +kernel
private theorem seed66 : seedTest 66 8 (nearMin 66) = true := by decide +kernel
private theorem seed67 : seedTest 67 8 (nearMin 67) = true := by decide +kernel
private theorem seed68 : seedTest 68 8 (nearMin 68) = true := by decide +kernel
private theorem seed69 : seedTest 69 9 (nearMin 69) = true := by decide +kernel
private theorem seed70 : seedTest 70 9 (nearMin 70) = true := by decide +kernel
private theorem seed71 : seedTest 71 9 (nearMin 71) = true := by decide +kernel
private theorem seed72 : seedTest 72 9 (nearMin 72) = true := by decide +kernel
private theorem seed73 : seedTest 73 9 (nearMin 73) = true := by decide +kernel
private theorem seed74 : seedTest 74 9 (nearMin 74) = true := by decide +kernel
private theorem seed75 : seedTest 75 9 (nearMin 75) = true := by decide +kernel
private theorem seed76 : seedTest 76 9 (nearMin 76) = true := by decide +kernel
private theorem seed77 : seedTest 77 10 (nearMin 77) = true := by decide +kernel
private theorem seed78 : seedTest 78 10 (nearMin 78) = true := by decide +kernel
private theorem seed79 : seedTest 79 10 (nearMin 79) = true := by decide +kernel
private theorem seed80 : seedTest 80 10 (nearMin 80) = true := by decide +kernel
private theorem seed81 : seedTest 81 10 (nearMin 81) = true := by decide +kernel
private theorem seed82 : seedTest 82 10 (nearMin 82) = true := by decide +kernel
private theorem seed83 : seedTest 83 10 (nearMin 83) = true := by decide +kernel
private theorem seed84 : seedTest 84 10 (nearMin 84) = true := by decide +kernel
private theorem seed85 : seedTest 85 11 (nearMin 85) = true := by decide +kernel
private theorem seed86 : seedTest 86 11 (nearMin 86) = true := by decide +kernel
private theorem seed87 : seedTest 87 11 (nearMin 87) = true := by decide +kernel
private theorem seed88 : seedTest 88 11 (nearMin 88) = true := by decide +kernel
private theorem seed89 : seedTest 89 11 (nearMin 89) = true := by decide +kernel
private theorem seed90 : seedTest 90 11 (nearMin 90) = true := by decide +kernel
private theorem seed91 : seedTest 91 11 (nearMin 91) = true := by decide +kernel
private theorem seed92 : seedTest 92 12 (nearMin 92) = true := by decide +kernel
private theorem seed93 : seedTest 93 12 (nearMin 93) = true := by decide +kernel
private theorem seed94 : seedTest 94 12 (nearMin 94) = true := by decide +kernel
private theorem seed95 : seedTest 95 12 (nearMin 95) = true := by decide +kernel
private theorem seed96 : seedTest 96 12 (nearMin 96) = true := by decide +kernel
private theorem seed97 : seedTest 97 12 (nearMin 97) = true := by decide +kernel
private theorem seed98 : seedTest 98 12 (nearMin 98) = true := by decide +kernel
private theorem seed99 : seedTest 99 12 (nearMin 99) = true := by decide +kernel
private theorem seed100 : seedTest 100 13 (nearMin 100) = true := by decide +kernel
private theorem seed101 : seedTest 101 13 (nearMin 101) = true := by decide +kernel
private theorem seed102 : seedTest 102 13 (nearMin 102) = true := by decide +kernel
private theorem seed103 : seedTest 103 13 (nearMin 103) = true := by decide +kernel
private theorem seed104 : seedTest 104 13 (nearMin 104) = true := by decide +kernel
private theorem seed105 : seedTest 105 13 (nearMin 105) = true := by decide +kernel
private theorem seed106 : seedTest 106 13 (nearMin 106) = true := by decide +kernel
private theorem seed107 : seedTest 107 13 (nearMin 107) = true := by decide +kernel
private theorem seed108 : seedTest 108 14 (nearMin 108) = true := by decide +kernel
private theorem seed109 : seedTest 109 14 (nearMin 109) = true := by decide +kernel
private theorem seed110 : seedTest 110 14 (nearMin 110) = true := by decide +kernel
private theorem seed111 : seedTest 111 14 (nearMin 111) = true := by decide +kernel
private theorem seed112 : seedTest 112 14 (nearMin 112) = true := by decide +kernel
private theorem seed113 : seedTest 113 14 (nearMin 113) = true := by decide +kernel
private theorem seed114 : seedTest 114 14 (nearMin 114) = true := by decide +kernel
private theorem seed115 : seedTest 115 15 (nearMin 115) = true := by decide +kernel
private theorem seed116 : seedTest 116 15 (nearMin 116) = true := by decide +kernel
private theorem seed117 : seedTest 117 15 (nearMin 117) = true := by decide +kernel
private theorem seed118 : seedTest 118 15 (nearMin 118) = true := by decide +kernel
private theorem seed119 : seedTest 119 15 (nearMin 119) = true := by decide +kernel
private theorem seed120 : seedTest 120 15 (nearMin 120) = true := by decide +kernel
private theorem seed121 : seedTest 121 15 (nearMin 121) = true := by decide +kernel
private theorem seed122 : seedTest 122 15 (nearMin 122) = true := by decide +kernel
private theorem seed123 : seedTest 123 16 (nearMin 123) = true := by decide +kernel
private theorem seed124 : seedTest 124 16 (nearMin 124) = true := by decide +kernel
private theorem seed125 : seedTest 125 16 (nearMin 125) = true := by decide +kernel
private theorem seed126 : seedTest 126 16 (nearMin 126) = true := by decide +kernel
private theorem seed127 : seedTest 127 16 (nearMin 127) = true := by decide +kernel
private theorem seed128 : seedTest 128 16 (nearMin 128) = true := by decide +kernel
private theorem seed129 : seedTest 129 16 (nearMin 129) = true := by decide +kernel
private theorem seed130 : seedTest 130 16 (nearMin 130) = true := by decide +kernel
private theorem seed131 : seedTest 131 17 (nearMin 131) = true := by decide +kernel
private theorem seed132 : seedTest 132 17 (nearMin 132) = true := by decide +kernel
private theorem seed133 : seedTest 133 17 (nearMin 133) = true := by decide +kernel
private theorem seed134 : seedTest 134 17 (nearMin 134) = true := by decide +kernel
private theorem seed135 : seedTest 135 17 (nearMin 135) = true := by decide +kernel
private theorem seed136 : seedTest 136 17 (nearMin 136) = true := by decide +kernel
private theorem seed137 : seedTest 137 17 (nearMin 137) = true := by decide +kernel
private theorem seed138 : seedTest 138 18 (nearMin 138) = true := by decide +kernel
private theorem seed139 : seedTest 139 18 (nearMin 139) = true := by decide +kernel
private theorem seed140 : seedTest 140 18 (nearMin 140) = true := by decide +kernel
private theorem seed141 : seedTest 141 18 (nearMin 141) = true := by decide +kernel
private theorem seed142 : seedTest 142 18 (nearMin 142) = true := by decide +kernel
private theorem seed143 : seedTest 143 18 (nearMin 143) = true := by decide +kernel
private theorem seed144 : seedTest 144 18 (nearMin 144) = true := by decide +kernel
private theorem seed145 : seedTest 145 18 (nearMin 145) = true := by decide +kernel
private theorem seed146 : seedTest 146 19 (nearMin 146) = true := by decide +kernel
private theorem seed147 : seedTest 147 19 (nearMin 147) = true := by decide +kernel
private theorem seed148 : seedTest 148 19 (nearMin 148) = true := by decide +kernel
private theorem seed149 : seedTest 149 19 (nearMin 149) = true := by decide +kernel
private theorem seed150 : seedTest 150 19 (nearMin 150) = true := by decide +kernel
private theorem seed151 : seedTest 151 19 (nearMin 151) = true := by decide +kernel
private theorem seed152 : seedTest 152 19 (nearMin 152) = true := by decide +kernel
private theorem seed153 : seedTest 153 19 (nearMin 153) = true := by decide +kernel
private theorem seed154 : seedTest 154 20 (nearMin 154) = true := by decide +kernel
private theorem seed155 : seedTest 155 20 (nearMin 155) = true := by decide +kernel
private theorem seed156 : seedTest 156 20 (nearMin 156) = true := by decide +kernel
private theorem seed157 : seedTest 157 20 (nearMin 157) = true := by decide +kernel
private theorem seed158 : seedTest 158 20 (nearMin 158) = true := by decide +kernel
private theorem seed159 : seedTest 159 20 (nearMin 159) = true := by decide +kernel
private theorem seed160 : seedTest 160 20 (nearMin 160) = true := by decide +kernel
private theorem seed161 : seedTest 161 21 (nearMin 161) = true := by decide +kernel
private theorem seed162 : seedTest 162 21 (nearMin 162) = true := by decide +kernel
private theorem seed163 : seedTest 163 21 (nearMin 163) = true := by decide +kernel
private theorem seed164 : seedTest 164 21 (nearMin 164) = true := by decide +kernel
private theorem seed165 : seedTest 165 21 (nearMin 165) = true := by decide +kernel
private theorem seed166 : seedTest 166 21 (nearMin 166) = true := by decide +kernel
private theorem seed167 : seedTest 167 21 (nearMin 167) = true := by decide +kernel
private theorem seed168 : seedTest 168 21 (nearMin 168) = true := by decide +kernel
private theorem seed169 : seedTest 169 22 (nearMin 169) = true := by decide +kernel
private theorem seed170 : seedTest 170 22 (nearMin 170) = true := by decide +kernel
private theorem seed171 : seedTest 171 22 (nearMin 171) = true := by decide +kernel
private theorem seed172 : seedTest 172 22 (nearMin 172) = true := by decide +kernel
private theorem seed173 : seedTest 173 22 (nearMin 173) = true := by decide +kernel
private theorem seed174 : seedTest 174 22 (nearMin 174) = true := by decide +kernel
private theorem seed175 : seedTest 175 22 (nearMin 175) = true := by decide +kernel
private theorem seed176 : seedTest 176 23 (nearMin 176) = true := by decide +kernel
private theorem seed177 : seedTest 177 23 (nearMin 177) = true := by decide +kernel
private theorem seed178 : seedTest 178 23 (nearMin 178) = true := by decide +kernel
private theorem seed179 : seedTest 179 23 (nearMin 179) = true := by decide +kernel
private theorem seed180 : seedTest 180 23 (nearMin 180) = true := by decide +kernel
private theorem seed181 : seedTest 181 23 (nearMin 181) = true := by decide +kernel
private theorem seed182 : seedTest 182 23 (nearMin 182) = true := by decide +kernel
private theorem seed183 : seedTest 183 23 (nearMin 183) = true := by decide +kernel
private theorem seed184 : seedTest 184 24 (nearMin 184) = true := by decide +kernel
private theorem seed185 : seedTest 185 24 (nearMin 185) = true := by decide +kernel
private theorem seed186 : seedTest 186 24 (nearMin 186) = true := by decide +kernel
private theorem seed187 : seedTest 187 24 (nearMin 187) = true := by decide +kernel
private theorem seed188 : seedTest 188 24 (nearMin 188) = true := by decide +kernel
private theorem seed189 : seedTest 189 24 (nearMin 189) = true := by decide +kernel
private theorem seed190 : seedTest 190 24 (nearMin 190) = true := by decide +kernel
private theorem seed191 : seedTest 191 24 (nearMin 191) = true := by decide +kernel
private theorem seed192 : seedTest 192 25 (nearMin 192) = true := by decide +kernel
private theorem seed193 : seedTest 193 25 (nearMin 193) = true := by decide +kernel
private theorem seed194 : seedTest 194 25 (nearMin 194) = true := by decide +kernel
private theorem seed195 : seedTest 195 25 (nearMin 195) = true := by decide +kernel
private theorem seed196 : seedTest 196 25 (nearMin 196) = true := by decide +kernel
private theorem seed197 : seedTest 197 25 (nearMin 197) = true := by decide +kernel
private theorem seed198 : seedTest 198 25 (nearMin 198) = true := by decide +kernel
private theorem seed199 : seedTest 199 26 (nearMin 199) = true := by decide +kernel

lemma seed_table (hn : 24 ≤ n) (hb : n ≤ 199) :
    ∃ t, seedTest n t (nearMin n) = true := by
  interval_cases n
  · exact ⟨_,seed24⟩
  · exact ⟨_,seed25⟩
  · exact ⟨_,seed26⟩
  · exact ⟨_,seed27⟩
  · exact ⟨_,seed28⟩
  · exact ⟨_,seed29⟩
  · exact ⟨_,seed30⟩
  · exact ⟨_,seed31⟩
  · exact ⟨_,seed32⟩
  · exact ⟨_,seed33⟩
  · exact ⟨_,seed34⟩
  · exact ⟨_,seed35⟩
  · exact ⟨_,seed36⟩
  · exact ⟨_,seed37⟩
  · exact ⟨_,seed38⟩
  · exact ⟨_,seed39⟩
  · exact ⟨_,seed40⟩
  · exact ⟨_,seed41⟩
  · exact ⟨_,seed42⟩
  · exact ⟨_,seed43⟩
  · exact ⟨_,seed44⟩
  · exact ⟨_,seed45⟩
  · exact ⟨_,seed46⟩
  · exact ⟨_,seed47⟩
  · exact ⟨_,seed48⟩
  · exact ⟨_,seed49⟩
  · exact ⟨_,seed50⟩
  · exact ⟨_,seed51⟩
  · exact ⟨_,seed52⟩
  · exact ⟨_,seed53⟩
  · exact ⟨_,seed54⟩
  · exact ⟨_,seed55⟩
  · exact ⟨_,seed56⟩
  · exact ⟨_,seed57⟩
  · exact ⟨_,seed58⟩
  · exact ⟨_,seed59⟩
  · exact ⟨_,seed60⟩
  · exact ⟨_,seed61⟩
  · exact ⟨_,seed62⟩
  · exact ⟨_,seed63⟩
  · exact ⟨_,seed64⟩
  · exact ⟨_,seed65⟩
  · exact ⟨_,seed66⟩
  · exact ⟨_,seed67⟩
  · exact ⟨_,seed68⟩
  · exact ⟨_,seed69⟩
  · exact ⟨_,seed70⟩
  · exact ⟨_,seed71⟩
  · exact ⟨_,seed72⟩
  · exact ⟨_,seed73⟩
  · exact ⟨_,seed74⟩
  · exact ⟨_,seed75⟩
  · exact ⟨_,seed76⟩
  · exact ⟨_,seed77⟩
  · exact ⟨_,seed78⟩
  · exact ⟨_,seed79⟩
  · exact ⟨_,seed80⟩
  · exact ⟨_,seed81⟩
  · exact ⟨_,seed82⟩
  · exact ⟨_,seed83⟩
  · exact ⟨_,seed84⟩
  · exact ⟨_,seed85⟩
  · exact ⟨_,seed86⟩
  · exact ⟨_,seed87⟩
  · exact ⟨_,seed88⟩
  · exact ⟨_,seed89⟩
  · exact ⟨_,seed90⟩
  · exact ⟨_,seed91⟩
  · exact ⟨_,seed92⟩
  · exact ⟨_,seed93⟩
  · exact ⟨_,seed94⟩
  · exact ⟨_,seed95⟩
  · exact ⟨_,seed96⟩
  · exact ⟨_,seed97⟩
  · exact ⟨_,seed98⟩
  · exact ⟨_,seed99⟩
  · exact ⟨_,seed100⟩
  · exact ⟨_,seed101⟩
  · exact ⟨_,seed102⟩
  · exact ⟨_,seed103⟩
  · exact ⟨_,seed104⟩
  · exact ⟨_,seed105⟩
  · exact ⟨_,seed106⟩
  · exact ⟨_,seed107⟩
  · exact ⟨_,seed108⟩
  · exact ⟨_,seed109⟩
  · exact ⟨_,seed110⟩
  · exact ⟨_,seed111⟩
  · exact ⟨_,seed112⟩
  · exact ⟨_,seed113⟩
  · exact ⟨_,seed114⟩
  · exact ⟨_,seed115⟩
  · exact ⟨_,seed116⟩
  · exact ⟨_,seed117⟩
  · exact ⟨_,seed118⟩
  · exact ⟨_,seed119⟩
  · exact ⟨_,seed120⟩
  · exact ⟨_,seed121⟩
  · exact ⟨_,seed122⟩
  · exact ⟨_,seed123⟩
  · exact ⟨_,seed124⟩
  · exact ⟨_,seed125⟩
  · exact ⟨_,seed126⟩
  · exact ⟨_,seed127⟩
  · exact ⟨_,seed128⟩
  · exact ⟨_,seed129⟩
  · exact ⟨_,seed130⟩
  · exact ⟨_,seed131⟩
  · exact ⟨_,seed132⟩
  · exact ⟨_,seed133⟩
  · exact ⟨_,seed134⟩
  · exact ⟨_,seed135⟩
  · exact ⟨_,seed136⟩
  · exact ⟨_,seed137⟩
  · exact ⟨_,seed138⟩
  · exact ⟨_,seed139⟩
  · exact ⟨_,seed140⟩
  · exact ⟨_,seed141⟩
  · exact ⟨_,seed142⟩
  · exact ⟨_,seed143⟩
  · exact ⟨_,seed144⟩
  · exact ⟨_,seed145⟩
  · exact ⟨_,seed146⟩
  · exact ⟨_,seed147⟩
  · exact ⟨_,seed148⟩
  · exact ⟨_,seed149⟩
  · exact ⟨_,seed150⟩
  · exact ⟨_,seed151⟩
  · exact ⟨_,seed152⟩
  · exact ⟨_,seed153⟩
  · exact ⟨_,seed154⟩
  · exact ⟨_,seed155⟩
  · exact ⟨_,seed156⟩
  · exact ⟨_,seed157⟩
  · exact ⟨_,seed158⟩
  · exact ⟨_,seed159⟩
  · exact ⟨_,seed160⟩
  · exact ⟨_,seed161⟩
  · exact ⟨_,seed162⟩
  · exact ⟨_,seed163⟩
  · exact ⟨_,seed164⟩
  · exact ⟨_,seed165⟩
  · exact ⟨_,seed166⟩
  · exact ⟨_,seed167⟩
  · exact ⟨_,seed168⟩
  · exact ⟨_,seed169⟩
  · exact ⟨_,seed170⟩
  · exact ⟨_,seed171⟩
  · exact ⟨_,seed172⟩
  · exact ⟨_,seed173⟩
  · exact ⟨_,seed174⟩
  · exact ⟨_,seed175⟩
  · exact ⟨_,seed176⟩
  · exact ⟨_,seed177⟩
  · exact ⟨_,seed178⟩
  · exact ⟨_,seed179⟩
  · exact ⟨_,seed180⟩
  · exact ⟨_,seed181⟩
  · exact ⟨_,seed182⟩
  · exact ⟨_,seed183⟩
  · exact ⟨_,seed184⟩
  · exact ⟨_,seed185⟩
  · exact ⟨_,seed186⟩
  · exact ⟨_,seed187⟩
  · exact ⟨_,seed188⟩
  · exact ⟨_,seed189⟩
  · exact ⟨_,seed190⟩
  · exact ⟨_,seed191⟩
  · exact ⟨_,seed192⟩
  · exact ⟨_,seed193⟩
  · exact ⟨_,seed194⟩
  · exact ⟨_,seed195⟩
  · exact ⟨_,seed196⟩
  · exact ⟨_,seed197⟩
  · exact ⟨_,seed198⟩
  · exact ⟨_,seed199⟩

lemma missing_lower (hn : 24 ≤ X.card) (hb : X.card ≤ 199)
    (hx : x ∈ X) (hu : F ⊆ X.powersetCard 4) (hf : Admissible F)
    (hc : F.card = bound X.card 4)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4)
    (h : ¬ (missing X 4 F x).card ≤ 1) :
    nearMin X.card ≤ (missing X 4 F x).card := by
  obtain ⟨t,ht⟩ := seed_table hn hb
  exact seed_bound hn hx hu hf hc hi h ht

#print axioms missing_lower
end Four
end Furedi.Small
