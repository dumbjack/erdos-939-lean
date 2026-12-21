module
public import Erdos939.Mask42Bucket11
public import Erdos939.Mask42Bucket5
public import Erdos939.Mask42S11C0
public import Erdos939.Mask42S11C1
public import Erdos939.Mask42S11C2
public import Erdos939.Mask42S11C3
public import Erdos939.Mask42D11C0
public import Erdos939.Mask42D11C1
public import Erdos939.Mask42D11C2
public import Erdos939.Mask42D11C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s11chunks : List (List (Nat × List Nat)) := [m42s11rows0, m42s11rows1, m42s11rows2, m42s11rows3]

def m42s11rows : List (Nat × List Nat) := m42s11chunks.flatten

theorem m42s11checks : allSumCerts m42M m42em m42bm5 m42EFast m42K5 m42s11rows = true := by
  exact (sumCert_append m42s11check0 (sumCert_append m42s11check1 (sumCert_append m42s11check2 (sumCert_append m42s11check3 (show allSumCerts m42M m42em m42bm5 m42EFast m42K5 [] = true from rfl)))))

theorem m42s11rowmap : m42s11rows.map Prod.fst = m42O11.values := by decide

theorem m42s11 : sumRows m42ev (m42O 11).values (m42O 5).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket5 m42s11checks
  rw [m42s11rowmap] at h
  exact h

def m42d11chunks : List (List (Nat × List Nat)) := [m42d11rows0, m42d11rows1, m42d11rows2, m42d11rows3]

def m42d11rows : List (Nat × List Nat) := m42d11chunks.flatten

theorem m42d11checks : allDiffCerts m42M m42em m42bm11 m42EFast m42K11 m42d11rows = true := by
  exact (diffCert_append m42d11check0 (diffCert_append m42d11check1 (diffCert_append m42d11check2 (diffCert_append m42d11check3 (show allDiffCerts m42M m42em m42bm11 m42EFast m42K11 [] = true from rfl)))))

theorem m42d11rowmap : m42d11rows.map Prod.fst = m42O11.values := by decide

theorem m42d11 : diffRows m42ev (m42O 11).values (m42O 11).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket11 m42d11checks
  rw [m42d11rowmap] at h
  exact h

end JSP000780.Finite
