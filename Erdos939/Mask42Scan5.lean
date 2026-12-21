module
public import Erdos939.Mask42Bucket5
public import Erdos939.Mask42Bucket11
public import Erdos939.Mask42S5C0
public import Erdos939.Mask42S5C1
public import Erdos939.Mask42S5C2
public import Erdos939.Mask42S5C3
public import Erdos939.Mask42D5C0
public import Erdos939.Mask42D5C1
public import Erdos939.Mask42D5C2
public import Erdos939.Mask42D5C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s5chunks : List (List (Nat × List Nat)) := [m42s5rows0, m42s5rows1, m42s5rows2, m42s5rows3]

def m42s5rows : List (Nat × List Nat) := m42s5chunks.flatten

theorem m42s5checks : allSumCerts m42M m42em m42bm11 m42EFast m42K11 m42s5rows = true := by
  exact (sumCert_append m42s5check0 (sumCert_append m42s5check1 (sumCert_append m42s5check2 (sumCert_append m42s5check3 (show allSumCerts m42M m42em m42bm11 m42EFast m42K11 [] = true from rfl)))))

theorem m42s5rowmap : m42s5rows.map Prod.fst = m42O5.values := by decide

theorem m42s5 : sumRows m42ev (m42O 5).values (m42O 11).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket11 m42s5checks
  rw [m42s5rowmap] at h
  exact h

def m42d5chunks : List (List (Nat × List Nat)) := [m42d5rows0, m42d5rows1, m42d5rows2, m42d5rows3]

def m42d5rows : List (Nat × List Nat) := m42d5chunks.flatten

theorem m42d5checks : allDiffCerts m42M m42em m42bm5 m42EFast m42K5 m42d5rows = true := by
  exact (diffCert_append m42d5check0 (diffCert_append m42d5check1 (diffCert_append m42d5check2 (diffCert_append m42d5check3 (show allDiffCerts m42M m42em m42bm5 m42EFast m42K5 [] = true from rfl)))))

theorem m42d5rowmap : m42d5rows.map Prod.fst = m42O5.values := by decide

theorem m42d5 : diffRows m42ev (m42O 5).values (m42O 5).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket5 m42d5checks
  rw [m42d5rowmap] at h
  exact h

end JSP000780.Finite
