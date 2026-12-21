module
public import Erdos939.Mask42Bucket9
public import Erdos939.Mask42Bucket7
public import Erdos939.Mask42S9C0
public import Erdos939.Mask42S9C1
public import Erdos939.Mask42S9C2
public import Erdos939.Mask42S9C3
public import Erdos939.Mask42S9C4
public import Erdos939.Mask42S9C5
public import Erdos939.Mask42D9C0
public import Erdos939.Mask42D9C1
public import Erdos939.Mask42D9C2
public import Erdos939.Mask42D9C3
public import Erdos939.Mask42D9C4
public import Erdos939.Mask42D9C5

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s9chunks : List (List (Nat × List Nat)) := [m42s9rows0, m42s9rows1, m42s9rows2, m42s9rows3, m42s9rows4, m42s9rows5]

def m42s9rows : List (Nat × List Nat) := m42s9chunks.flatten

theorem m42s9checks : allSumCerts m42M m42em m42bm7 m42EFast m42K7 m42s9rows = true := by
  exact (sumCert_append m42s9check0 (sumCert_append m42s9check1 (sumCert_append m42s9check2 (sumCert_append m42s9check3 (sumCert_append m42s9check4 (sumCert_append m42s9check5 (show allSumCerts m42M m42em m42bm7 m42EFast m42K7 [] = true from rfl)))))))

theorem m42s9rowmap : m42s9rows.map Prod.fst = m42O9.values := by decide

theorem m42s9 : sumRows m42ev (m42O 9).values (m42O 7).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket7 m42s9checks
  rw [m42s9rowmap] at h
  exact h

def m42d9chunks : List (List (Nat × List Nat)) := [m42d9rows0, m42d9rows1, m42d9rows2, m42d9rows3, m42d9rows4, m42d9rows5]

def m42d9rows : List (Nat × List Nat) := m42d9chunks.flatten

theorem m42d9checks : allDiffCerts m42M m42em m42bm9 m42EFast m42K9 m42d9rows = true := by
  exact (diffCert_append m42d9check0 (diffCert_append m42d9check1 (diffCert_append m42d9check2 (diffCert_append m42d9check3 (diffCert_append m42d9check4 (diffCert_append m42d9check5 (show allDiffCerts m42M m42em m42bm9 m42EFast m42K9 [] = true from rfl)))))))

theorem m42d9rowmap : m42d9rows.map Prod.fst = m42O9.values := by decide

theorem m42d9 : diffRows m42ev (m42O 9).values (m42O 9).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket9 m42d9checks
  rw [m42d9rowmap] at h
  exact h

end JSP000780.Finite
