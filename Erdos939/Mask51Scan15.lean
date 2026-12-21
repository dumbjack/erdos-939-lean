module
public import Erdos939.Mask51Bucket15
public import Erdos939.Mask51Bucket17
public import Erdos939.Mask51S15C0
public import Erdos939.Mask51S15C1
public import Erdos939.Mask51S15C2
public import Erdos939.Mask51S15C3
public import Erdos939.Mask51D15C0
public import Erdos939.Mask51D15C1
public import Erdos939.Mask51D15C2
public import Erdos939.Mask51D15C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s15rows : List (Nat × List Nat) := [m51s15rows0, m51s15rows1, m51s15rows2, m51s15rows3].flatten

theorem m51s15checks : allSumCerts m51M m51em m51bm17 m51EFast m51K17 m51s15rows = true := by
  exact (sumCert_append m51s15check0 (sumCert_append m51s15check1 (sumCert_append m51s15check2 (sumCert_append m51s15check3 (show allSumCerts m51M m51em m51bm17 m51EFast m51K17 [] = true from rfl)))))

theorem m51s15rowmap : m51s15rows.map Prod.fst = m51O15.values := by decide

theorem m51s15 : sumRows m51ev (m51O 15).values (m51O 17).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket17 m51s15checks
  rw [m51s15rowmap] at h
  exact h

def m51d15rows : List (Nat × List Nat) := [m51d15rows0, m51d15rows1, m51d15rows2, m51d15rows3].flatten

theorem m51d15checks : allDiffCerts m51M m51em m51bm15 m51EFast m51K15 m51d15rows = true := by
  exact (diffCert_append m51d15check0 (diffCert_append m51d15check1 (diffCert_append m51d15check2 (diffCert_append m51d15check3 (show allDiffCerts m51M m51em m51bm15 m51EFast m51K15 [] = true from rfl)))))

theorem m51d15rowmap : m51d15rows.map Prod.fst = m51O15.values := by decide

theorem m51d15 : diffRows m51ev (m51O 15).values (m51O 15).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket15 m51d15checks
  rw [m51d15rowmap] at h
  exact h

end JSP000780.Finite
