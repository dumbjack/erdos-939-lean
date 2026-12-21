module
public import Erdos939.Mask51Bucket9
public import Erdos939.Mask51Bucket23
public import Erdos939.Mask51S9C0
public import Erdos939.Mask51S9C1
public import Erdos939.Mask51S9C2
public import Erdos939.Mask51S9C3
public import Erdos939.Mask51S9C4
public import Erdos939.Mask51D9C0
public import Erdos939.Mask51D9C1
public import Erdos939.Mask51D9C2
public import Erdos939.Mask51D9C3
public import Erdos939.Mask51D9C4

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s9rows : List (Nat × List Nat) := [m51s9rows0, m51s9rows1, m51s9rows2, m51s9rows3, m51s9rows4].flatten

theorem m51s9checks : allSumCerts m51M m51em m51bm23 m51EFast m51K23 m51s9rows = true := by
  exact (sumCert_append m51s9check0 (sumCert_append m51s9check1 (sumCert_append m51s9check2 (sumCert_append m51s9check3 (sumCert_append m51s9check4 (show allSumCerts m51M m51em m51bm23 m51EFast m51K23 [] = true from rfl))))))

theorem m51s9rowmap : m51s9rows.map Prod.fst = m51O9.values := by decide

theorem m51s9 : sumRows m51ev (m51O 9).values (m51O 23).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket23 m51s9checks
  rw [m51s9rowmap] at h
  exact h

def m51d9rows : List (Nat × List Nat) := [m51d9rows0, m51d9rows1, m51d9rows2, m51d9rows3, m51d9rows4].flatten

theorem m51d9checks : allDiffCerts m51M m51em m51bm9 m51EFast m51K9 m51d9rows = true := by
  exact (diffCert_append m51d9check0 (diffCert_append m51d9check1 (diffCert_append m51d9check2 (diffCert_append m51d9check3 (diffCert_append m51d9check4 (show allDiffCerts m51M m51em m51bm9 m51EFast m51K9 [] = true from rfl))))))

theorem m51d9rowmap : m51d9rows.map Prod.fst = m51O9.values := by decide

theorem m51d9 : diffRows m51ev (m51O 9).values (m51O 9).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket9 m51d9checks
  rw [m51d9rowmap] at h
  exact h

end JSP000780.Finite
