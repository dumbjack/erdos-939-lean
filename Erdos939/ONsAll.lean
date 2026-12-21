module
public import Erdos939.ONsO0_0
public import Erdos939.ONsO0_1
public import Erdos939.ONsO1_0
public import Erdos939.ONsO1_1
public import Erdos939.ONsO1_2
public import Erdos939.ONsO1_3
public import Erdos939.ONsO2_0
public import Erdos939.ONsO2_1
public import Erdos939.ONsO2_2
public import Erdos939.ONsO2_3
public import Erdos939.ONsO2_4
public import Erdos939.ONsO2_5
public import Erdos939.ONsO2_6
public import Erdos939.ONsO2_7
public import Erdos939.ONsO3_0
public import Erdos939.ONsO3_1
public import Erdos939.ONsO3_2
public import Erdos939.ONsO3_3
public import Erdos939.ONsO3_4
public import Erdos939.ONsO3_5
public import Erdos939.ONsO3_6
public import Erdos939.ONsO3_7
public import Erdos939.ONsO4_0
public import Erdos939.ONsO4_1
public import Erdos939.ONsO4_2
public import Erdos939.ONsO4_3
public import Erdos939.ONsO4_4
public import Erdos939.ONsO4_5
public import Erdos939.ONsO4_6
public import Erdos939.ONsO4_7

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def oNsAll : Nat → SearchTree
  | 1 => oNs1
  | 3 => oNs3
  | 5 => oNs5
  | 7 => oNs7
  | 9 => oNs9
  | 11 => oNs11
  | 13 => oNs13
  | 15 => oNs15
  | 17 => oNs17
  | 19 => oNs19
  | 21 => oNs21
  | 23 => oNs23
  | 25 => oNs25
  | 27 => oNs27
  | 29 => oNs29
  | 31 => oNs31
  | 33 => oNs33
  | 35 => oNs35
  | 37 => oNs37
  | 39 => oNs39
  | 41 => oNs41
  | 43 => oNs43
  | 45 => oNs45
  | 47 => oNs47
  | 49 => oNs49
  | 51 => oNs51
  | 53 => oNs53
  | 55 => oNs55
  | 57 => oNs57
  | 59 => oNs59
  | 61 => oNs61
  | 63 => oNs63
  | 65 => oNs65
  | 67 => oNs67
  | 69 => oNs69
  | 71 => oNs71
  | 73 => oNs73
  | 75 => oNs75
  | 77 => oNs77
  | 79 => oNs79
  | 81 => oNs81
  | 83 => oNs83
  | 85 => oNs85
  | 87 => oNs87
  | 89 => oNs89
  | 91 => oNs91
  | 93 => oNs93
  | 95 => oNs95
  | 97 => oNs97
  | 99 => oNs99
  | 101 => oNs101
  | 103 => oNs103
  | 105 => oNs105
  | 107 => oNs107
  | 109 => oNs109
  | 111 => oNs111
  | 113 => oNs113
  | 115 => oNs115
  | 117 => oNs117
  | 119 => oNs119
  | 121 => oNs121
  | 123 => oNs123
  | 125 => oNs125
  | 127 => oNs127
  | 129 => oNs129
  | 131 => oNs131
  | 133 => oNs133
  | 135 => oNs135
  | 137 => oNs137
  | 139 => oNs139
  | 141 => oNs141
  | 143 => oNs143
  | 145 => oNs145
  | 147 => oNs147
  | 149 => oNs149
  | 151 => oNs151
  | 153 => oNs153
  | 155 => oNs155
  | 157 => oNs157
  | 159 => oNs159
  | 161 => oNs161
  | 163 => oNs163
  | 165 => oNs165
  | 167 => oNs167
  | 169 => oNs169
  | 171 => oNs171
  | 173 => oNs173
  | 175 => oNs175
  | 177 => oNs177
  | 179 => oNs179
  | 181 => oNs181
  | 183 => oNs183
  | 185 => oNs185
  | 187 => oNs187
  | 189 => oNs189
  | 191 => oNs191
  | 193 => oNs193
  | 195 => oNs195
  | 197 => oNs197
  | 199 => oNs199
  | 201 => oNs201
  | 203 => oNs203
  | 205 => oNs205
  | 207 => oNs207
  | 209 => oNs209
  | 211 => oNs211
  | 213 => oNs213
  | 215 => oNs215
  | 217 => oNs217
  | 219 => oNs219
  | 221 => oNs221
  | 223 => oNs223
  | 225 => oNs225
  | 227 => oNs227
  | 229 => oNs229
  | 231 => oNs231
  | 233 => oNs233
  | 235 => oNs235
  | 237 => oNs237
  | 239 => oNs239
  | _ => SearchTree.empty
def oNsCov (n : Nat) : Bool := (oNsAll (n % 240)).has n
theorem oNsAll_has_mem {r n : Nat} (h : (oNsAll r).has n = true) : r ∈ [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,127,129,131,133,135,137,139,141,143,145,147,149,151,153,155,157,159,161,163,165,167,169,171,173,175,177,179,181,183,185,187,189,191,193,195,197,199,201,203,205,207,209,211,213,215,217,219,221,223,225,227,229,231,233,235,237,239] := by
  unfold oNsAll at h
  split at h
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact False.elim (Bool.false_ne_true h)

end JSP000780.Finite
