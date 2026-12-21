module
public import Erdos939.Mask42Bucket13
public import Erdos939.Mask42Bucket3
public import Erdos939.Mask42S13C0
public import Erdos939.Mask42S13C1
public import Erdos939.Mask42S13C2
public import Erdos939.Mask42D13C0
public import Erdos939.Mask42D13C1
public import Erdos939.Mask42D13C2

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s13chunks : List (List (Nat × List Nat)) := [m42s13rows0, m42s13rows1, m42s13rows2]

def m42s13rows : List (Nat × List Nat) := m42s13chunks.flatten

theorem m42s13checks : allSumCerts m42M m42em m42bm3 m42EFast m42K3 m42s13rows = true := by
  exact (sumCert_append m42s13check0 (sumCert_append m42s13check1 (sumCert_append m42s13check2 (show allSumCerts m42M m42em m42bm3 m42EFast m42K3 [] = true from rfl))))

theorem m42s13rowmap : m42s13rows.map Prod.fst = m42O13.values := by decide

theorem m42s13 : sumRows m42ev (m42O 13).values (m42O 3).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket3 m42s13checks
  rw [m42s13rowmap] at h
  exact h

def m42d13chunks : List (List (Nat × List Nat)) := [m42d13rows0, m42d13rows1, m42d13rows2]

def m42d13rows : List (Nat × List Nat) := m42d13chunks.flatten

theorem m42d13checks : allDiffCerts m42M m42em m42bm13 m42EFast m42K13 m42d13rows = true := by
  exact (diffCert_append m42d13check0 (diffCert_append m42d13check1 (diffCert_append m42d13check2 (show allDiffCerts m42M m42em m42bm13 m42EFast m42K13 [] = true from rfl))))

theorem m42d13rowmap : m42d13rows.map Prod.fst = m42O13.values := by decide

theorem m42d13 : diffRows m42ev (m42O 13).values (m42O 13).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket13 m42d13checks
  rw [m42d13rowmap] at h
  exact h

end JSP000780.Finite
