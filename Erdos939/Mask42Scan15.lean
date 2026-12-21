module
public import Erdos939.Mask42Bucket15
public import Erdos939.Mask42Bucket1
public import Erdos939.Mask42S15C0
public import Erdos939.Mask42S15C1
public import Erdos939.Mask42D15C0
public import Erdos939.Mask42D15C1

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s15chunks : List (List (Nat × List Nat)) := [m42s15rows0, m42s15rows1]

def m42s15rows : List (Nat × List Nat) := m42s15chunks.flatten

theorem m42s15checks : allSumCerts m42M m42em m42bm1 m42EFast m42K1 m42s15rows = true := by
  exact (sumCert_append m42s15check0 (sumCert_append m42s15check1 (show allSumCerts m42M m42em m42bm1 m42EFast m42K1 [] = true from rfl)))

theorem m42s15rowmap : m42s15rows.map Prod.fst = m42O15.values := by decide

theorem m42s15 : sumRows m42ev (m42O 15).values (m42O 1).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket1 m42s15checks
  rw [m42s15rowmap] at h
  exact h

def m42d15chunks : List (List (Nat × List Nat)) := [m42d15rows0, m42d15rows1]

def m42d15rows : List (Nat × List Nat) := m42d15chunks.flatten

theorem m42d15checks : allDiffCerts m42M m42em m42bm15 m42EFast m42K15 m42d15rows = true := by
  exact (diffCert_append m42d15check0 (diffCert_append m42d15check1 (show allDiffCerts m42M m42em m42bm15 m42EFast m42K15 [] = true from rfl)))

theorem m42d15rowmap : m42d15rows.map Prod.fst = m42O15.values := by decide

theorem m42d15 : diffRows m42ev (m42O 15).values (m42O 15).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket15 m42d15checks
  rw [m42d15rowmap] at h
  exact h

end JSP000780.Finite
