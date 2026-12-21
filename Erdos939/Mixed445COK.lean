module
public import Erdos939.Mixed445C48
public import Erdos939.Mask51Data

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

theorem mx445cok_1 : hiBucketsOK 1125899906842624 mx445C m51O1.values = true := by decide
theorem mx445cok_3 : hiBucketsOK 1125899906842624 mx445C m51O3.values = true := by decide
theorem mx445cok_5 : hiBucketsOK 1125899906842624 mx445C m51O5.values = true := by decide
theorem mx445cok_7 : hiBucketsOK 1125899906842624 mx445C m51O7.values = true := by decide
theorem mx445cok_9 : hiBucketsOK 1125899906842624 mx445C m51O9.values = true := by decide
theorem mx445cok_11 : hiBucketsOK 1125899906842624 mx445C m51O11.values = true := by decide
theorem mx445cok_13 : hiBucketsOK 1125899906842624 mx445C m51O13.values = true := by decide
theorem mx445cok_15 : hiBucketsOK 1125899906842624 mx445C m51O15.values = true := by decide
theorem mx445cok_17 : hiBucketsOK 1125899906842624 mx445C m51O17.values = true := by decide
theorem mx445cok_19 : hiBucketsOK 1125899906842624 mx445C m51O19.values = true := by decide
theorem mx445cok_21 : hiBucketsOK 1125899906842624 mx445C m51O21.values = true := by decide
theorem mx445cok_23 : hiBucketsOK 1125899906842624 mx445C m51O23.values = true := by decide
theorem mx445cok_25 : hiBucketsOK 1125899906842624 mx445C m51O25.values = true := by decide
theorem mx445cok_27 : hiBucketsOK 1125899906842624 mx445C m51O27.values = true := by decide
theorem mx445cok_29 : hiBucketsOK 1125899906842624 mx445C m51O29.values = true := by decide
theorem mx445cok_31 : hiBucketsOK 1125899906842624 mx445C m51O31.values = true := by decide
theorem mx445C_of_m51O (c : Nat) (hodd : c % 2 = 1) (hge : 1125899906842624 ≤ c)
    (hmem : c ∈ (m51O (c % 32)).values) : c ∈ mx445C (c % 48) := by
  generalize hr : c % 32 = r32 at hmem
  have h_r32 : r32 = 1 ∨ r32 = 3 ∨ r32 = 5 ∨ r32 = 7 ∨ r32 = 9 ∨ r32 = 11 ∨ r32 = 13 ∨ r32 = 15 ∨ r32 = 17 ∨ r32 = 19 ∨ r32 = 21 ∨ r32 = 23 ∨ r32 = 25 ∨ r32 = 27 ∨ r32 = 29 ∨ r32 = 31 := by omega
  rcases h_r32 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hiBucketsOK_sound mx445cok_1 hmem hge
  · exact hiBucketsOK_sound mx445cok_3 hmem hge
  · exact hiBucketsOK_sound mx445cok_5 hmem hge
  · exact hiBucketsOK_sound mx445cok_7 hmem hge
  · exact hiBucketsOK_sound mx445cok_9 hmem hge
  · exact hiBucketsOK_sound mx445cok_11 hmem hge
  · exact hiBucketsOK_sound mx445cok_13 hmem hge
  · exact hiBucketsOK_sound mx445cok_15 hmem hge
  · exact hiBucketsOK_sound mx445cok_17 hmem hge
  · exact hiBucketsOK_sound mx445cok_19 hmem hge
  · exact hiBucketsOK_sound mx445cok_21 hmem hge
  · exact hiBucketsOK_sound mx445cok_23 hmem hge
  · exact hiBucketsOK_sound mx445cok_25 hmem hge
  · exact hiBucketsOK_sound mx445cok_27 hmem hge
  · exact hiBucketsOK_sound mx445cok_29 hmem hge
  · exact hiBucketsOK_sound mx445cok_31 hmem hge
end JSP000780.Finite
