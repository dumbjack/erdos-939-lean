module
public import Erdos939.Mask42Bucket7
public import Erdos939.Mask42Bucket9
public import Erdos939.Mask42S7C0
public import Erdos939.Mask42S7C1
public import Erdos939.Mask42S7C2
public import Erdos939.Mask42D7C0
public import Erdos939.Mask42D7C1
public import Erdos939.Mask42D7C2

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s7chunks : List (List (Nat × List Nat)) := [m42s7rows0, m42s7rows1, m42s7rows2]

def m42s7rows : List (Nat × List Nat) := m42s7chunks.flatten

theorem m42s7checks : allSumCerts m42M m42em m42bm9 m42EFast m42K9 m42s7rows = true := by
  exact (sumCert_append m42s7check0 (sumCert_append m42s7check1 (sumCert_append m42s7check2 (show allSumCerts m42M m42em m42bm9 m42EFast m42K9 [] = true from rfl))))

theorem m42s7rowmap : m42s7rows.map Prod.fst = m42O7.values := by decide

theorem m42s7 : sumRows m42ev (m42O 7).values (m42O 9).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket9 m42s7checks
  rw [m42s7rowmap] at h
  exact h

def m42d7chunks : List (List (Nat × List Nat)) := [m42d7rows0, m42d7rows1, m42d7rows2]

def m42d7rows : List (Nat × List Nat) := m42d7chunks.flatten

theorem m42d7checks : allDiffCerts m42M m42em m42bm7 m42EFast m42K7 m42d7rows = true := by
  exact (diffCert_append m42d7check0 (diffCert_append m42d7check1 (diffCert_append m42d7check2 (show allDiffCerts m42M m42em m42bm7 m42EFast m42K7 [] = true from rfl))))

theorem m42d7rowmap : m42d7rows.map Prod.fst = m42O7.values := by decide

theorem m42d7 : diffRows m42ev (m42O 7).values (m42O 7).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket7 m42d7checks
  rw [m42d7rowmap] at h
  exact h

end JSP000780.Finite
