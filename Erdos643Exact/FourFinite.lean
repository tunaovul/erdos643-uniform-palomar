module

public import Erdos643Exact.FourSpan
public import Erdos643Exact.Prices24
public import Erdos643Exact.Prices28
public import Erdos643Exact.Prices31
public import Erdos643Exact.Prices35
public import Erdos643Exact.Prices41
public import Erdos643Exact.Prices61
public import Erdos643Exact.Prices81
public import Erdos643Exact.Prices101
public import Erdos643Exact.Prices121
public import Erdos643Exact.Prices141
public import Erdos643Exact.Prices161
public import Erdos643Exact.Prices181

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Rank-four centre lemma for sizes 24 through 199. -/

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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma price_cover (hn : 24 ≤ n) (hb : n ≤ 199) : Covered n (first4 n) (last4 n) := by
  interval_cases n
  · exact prices24
  · exact prices25
  · exact prices26
  · exact prices27
  · exact prices28
  · exact prices29
  · exact prices30
  · exact prices31
  · exact prices32
  · exact prices33
  · exact prices34
  · exact prices35
  · exact prices36
  · exact prices37
  · exact prices38
  · exact prices39
  · exact prices40
  · exact prices41
  · exact prices42
  · exact prices43
  · exact prices44
  · exact prices45
  · exact prices46
  · exact prices47
  · exact prices48
  · exact prices49
  · exact prices50
  · exact prices51
  · exact prices52
  · exact prices53
  · exact prices54
  · exact prices55
  · exact prices56
  · exact prices57
  · exact prices58
  · exact prices59
  · exact prices60
  · exact prices61
  · exact prices62
  · exact prices63
  · exact prices64
  · exact prices65
  · exact prices66
  · exact prices67
  · exact prices68
  · exact prices69
  · exact prices70
  · exact prices71
  · exact prices72
  · exact prices73
  · exact prices74
  · exact prices75
  · exact prices76
  · exact prices77
  · exact prices78
  · exact prices79
  · exact prices80
  · exact prices81
  · exact prices82
  · exact prices83
  · exact prices84
  · exact prices85
  · exact prices86
  · exact prices87
  · exact prices88
  · exact prices89
  · exact prices90
  · exact prices91
  · exact prices92
  · exact prices93
  · exact prices94
  · exact prices95
  · exact prices96
  · exact prices97
  · exact prices98
  · exact prices99
  · exact prices100
  · exact prices101
  · exact prices102
  · exact prices103
  · exact prices104
  · exact prices105
  · exact prices106
  · exact prices107
  · exact prices108
  · exact prices109
  · exact prices110
  · exact prices111
  · exact prices112
  · exact prices113
  · exact prices114
  · exact prices115
  · exact prices116
  · exact prices117
  · exact prices118
  · exact prices119
  · exact prices120
  · exact prices121
  · exact prices122
  · exact prices123
  · exact prices124
  · exact prices125
  · exact prices126
  · exact prices127
  · exact prices128
  · exact prices129
  · exact prices130
  · exact prices131
  · exact prices132
  · exact prices133
  · exact prices134
  · exact prices135
  · exact prices136
  · exact prices137
  · exact prices138
  · exact prices139
  · exact prices140
  · exact prices141
  · exact prices142
  · exact prices143
  · exact prices144
  · exact prices145
  · exact prices146
  · exact prices147
  · exact prices148
  · exact prices149
  · exact prices150
  · exact prices151
  · exact prices152
  · exact prices153
  · exact prices154
  · exact prices155
  · exact prices156
  · exact prices157
  · exact prices158
  · exact prices159
  · exact prices160
  · exact prices161
  · exact prices162
  · exact prices163
  · exact prices164
  · exact prices165
  · exact prices166
  · exact prices167
  · exact prices168
  · exact prices169
  · exact prices170
  · exact prices171
  · exact prices172
  · exact prices173
  · exact prices174
  · exact prices175
  · exact prices176
  · exact prices177
  · exact prices178
  · exact prices179
  · exact prices180
  · exact prices181
  · exact prices182
  · exact prices183
  · exact prices184
  · exact prices185
  · exact prices186
  · exact prices187
  · exact prices188
  · exact prices189
  · exact prices190
  · exact prices191
  · exact prices192
  · exact prices193
  · exact prices194
  · exact prices195
  · exact prices196
  · exact prices197
  · exact prices198
  · exact prices199

theorem four_finite (hn : 24 ≤ X.card) (hb : X.card ≤ 199)
    (hi : ∀ Z ⊆ X, 9 ≤ Z.card → Z.card < X.card → Upper Z 4) : Centre X 4 := by
  intro F hu hf hc
  obtain ⟨x,hx,hm⟩ := X.exists_max_image (degree F) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  by_contra g
  obtain ⟨p,i,j,e,l,u,r⟩ := price_cover hn hb (deg F x)
    (first_le (by omega) hu hc hm) (upper_last4 hn hb hx hu hf hc hi hm g)
  exact Rates.exclude (by omega) hx hu hf hc hi hm l u r

#print axioms four_finite
end Four
end Furedi.Small
