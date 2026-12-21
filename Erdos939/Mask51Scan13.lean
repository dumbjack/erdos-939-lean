module
public import Erdos939.Mask51Bucket13
public import Erdos939.Mask51Bucket19
public import Erdos939.Mask51S13C0
public import Erdos939.Mask51S13C1
public import Erdos939.Mask51S13C2
public import Erdos939.Mask51S13C3
public import Erdos939.Mask51D13C0
public import Erdos939.Mask51D13C1
public import Erdos939.Mask51D13C2
public import Erdos939.Mask51D13C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s13rows : List (Nat × List Nat) := [m51s13rows0, m51s13rows1, m51s13rows2, m51s13rows3].flatten

theorem m51s13checks : allSumCerts m51M m51em m51bm19 m51EFast m51K19 m51s13rows = true := by
  exact (sumCert_append m51s13check0 (sumCert_append m51s13check1 (sumCert_append m51s13check2 (sumCert_append m51s13check3 (show allSumCerts m51M m51em m51bm19 m51EFast m51K19 [] = true from rfl)))))

theorem m51s13rowmap : m51s13rows.map Prod.fst = m51O13.values := by decide

theorem m51s13 : sumRows m51ev (m51O 13).values (m51O 19).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket19 m51s13checks
  rw [m51s13rowmap] at h
  exact h

def m51d13rows : List (Nat × List Nat) := [m51d13rows0, m51d13rows1, m51d13rows2, m51d13rows3].flatten

theorem m51d13checks : allDiffCerts m51M m51em m51bm13 m51EFast m51K13 m51d13rows = true := by
  exact (diffCert_append m51d13check0 (diffCert_append m51d13check1 (diffCert_append m51d13check2 (diffCert_append m51d13check3 (show allDiffCerts m51M m51em m51bm13 m51EFast m51K13 [] = true from rfl)))))

theorem m51d13rowmap : m51d13rows.map Prod.fst = m51O13.values := by decide

theorem m51d13 : diffRows m51ev (m51O 13).values (m51O 13).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket13 m51d13checks
  rw [m51d13rowmap] at h
  exact h

end JSP000780.Finite
