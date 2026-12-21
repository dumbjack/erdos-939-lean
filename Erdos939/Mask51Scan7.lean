module
public import Erdos939.Mask51Bucket7
public import Erdos939.Mask51Bucket25
public import Erdos939.Mask51S7C0
public import Erdos939.Mask51S7C1
public import Erdos939.Mask51S7C2
public import Erdos939.Mask51S7C3
public import Erdos939.Mask51D7C0
public import Erdos939.Mask51D7C1
public import Erdos939.Mask51D7C2
public import Erdos939.Mask51D7C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s7rows : List (Nat × List Nat) := [m51s7rows0, m51s7rows1, m51s7rows2, m51s7rows3].flatten

theorem m51s7checks : allSumCerts m51M m51em m51bm25 m51EFast m51K25 m51s7rows = true := by
  exact (sumCert_append m51s7check0 (sumCert_append m51s7check1 (sumCert_append m51s7check2 (sumCert_append m51s7check3 (show allSumCerts m51M m51em m51bm25 m51EFast m51K25 [] = true from rfl)))))

theorem m51s7rowmap : m51s7rows.map Prod.fst = m51O7.values := by decide

theorem m51s7 : sumRows m51ev (m51O 7).values (m51O 25).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket25 m51s7checks
  rw [m51s7rowmap] at h
  exact h

def m51d7rows : List (Nat × List Nat) := [m51d7rows0, m51d7rows1, m51d7rows2, m51d7rows3].flatten

theorem m51d7checks : allDiffCerts m51M m51em m51bm7 m51EFast m51K7 m51d7rows = true := by
  exact (diffCert_append m51d7check0 (diffCert_append m51d7check1 (diffCert_append m51d7check2 (diffCert_append m51d7check3 (show allDiffCerts m51M m51em m51bm7 m51EFast m51K7 [] = true from rfl)))))

theorem m51d7rowmap : m51d7rows.map Prod.fst = m51O7.values := by decide

theorem m51d7 : diffRows m51ev (m51O 7).values (m51O 7).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket7 m51d7checks
  rw [m51d7rowmap] at h
  exact h

end JSP000780.Finite
