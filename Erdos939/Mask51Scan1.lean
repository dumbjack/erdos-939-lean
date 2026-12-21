module
public import Erdos939.Mask51Bucket1
public import Erdos939.Mask51Bucket31
public import Erdos939.Mask51S1C0
public import Erdos939.Mask51S1C1
public import Erdos939.Mask51S1C2
public import Erdos939.Mask51S1C3
public import Erdos939.Mask51S1C4
public import Erdos939.Mask51D1C0
public import Erdos939.Mask51D1C1
public import Erdos939.Mask51D1C2
public import Erdos939.Mask51D1C3
public import Erdos939.Mask51D1C4

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s1rows : List (Nat × List Nat) := [m51s1rows0, m51s1rows1, m51s1rows2, m51s1rows3, m51s1rows4].flatten

theorem m51s1checks : allSumCerts m51M m51em m51bm31 m51EFast m51K31 m51s1rows = true := by
  exact (sumCert_append m51s1check0 (sumCert_append m51s1check1 (sumCert_append m51s1check2 (sumCert_append m51s1check3 (sumCert_append m51s1check4 (show allSumCerts m51M m51em m51bm31 m51EFast m51K31 [] = true from rfl))))))

theorem m51s1rowmap : m51s1rows.map Prod.fst = m51O1.values := by decide

theorem m51s1 : sumRows m51ev (m51O 1).values (m51O 31).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket31 m51s1checks
  rw [m51s1rowmap] at h
  exact h

def m51d1rows : List (Nat × List Nat) := [m51d1rows0, m51d1rows1, m51d1rows2, m51d1rows3, m51d1rows4].flatten

theorem m51d1checks : allDiffCerts m51M m51em m51bm1 m51EFast m51K1 m51d1rows = true := by
  exact (diffCert_append m51d1check0 (diffCert_append m51d1check1 (diffCert_append m51d1check2 (diffCert_append m51d1check3 (diffCert_append m51d1check4 (show allDiffCerts m51M m51em m51bm1 m51EFast m51K1 [] = true from rfl))))))

theorem m51d1rowmap : m51d1rows.map Prod.fst = m51O1.values := by decide

theorem m51d1 : diffRows m51ev (m51O 1).values (m51O 1).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket1 m51d1checks
  rw [m51d1rowmap] at h
  exact h

end JSP000780.Finite
