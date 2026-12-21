module
public import Erdos939.Mask51Bucket5
public import Erdos939.Mask51Bucket27
public import Erdos939.Mask51S5C0
public import Erdos939.Mask51S5C1
public import Erdos939.Mask51S5C2
public import Erdos939.Mask51S5C3
public import Erdos939.Mask51D5C0
public import Erdos939.Mask51D5C1
public import Erdos939.Mask51D5C2
public import Erdos939.Mask51D5C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s5rows : List (Nat × List Nat) := [m51s5rows0, m51s5rows1, m51s5rows2, m51s5rows3].flatten

theorem m51s5checks : allSumCerts m51M m51em m51bm27 m51EFast m51K27 m51s5rows = true := by
  exact (sumCert_append m51s5check0 (sumCert_append m51s5check1 (sumCert_append m51s5check2 (sumCert_append m51s5check3 (show allSumCerts m51M m51em m51bm27 m51EFast m51K27 [] = true from rfl)))))

theorem m51s5rowmap : m51s5rows.map Prod.fst = m51O5.values := by decide

theorem m51s5 : sumRows m51ev (m51O 5).values (m51O 27).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket27 m51s5checks
  rw [m51s5rowmap] at h
  exact h

def m51d5rows : List (Nat × List Nat) := [m51d5rows0, m51d5rows1, m51d5rows2, m51d5rows3].flatten

theorem m51d5checks : allDiffCerts m51M m51em m51bm5 m51EFast m51K5 m51d5rows = true := by
  exact (diffCert_append m51d5check0 (diffCert_append m51d5check1 (diffCert_append m51d5check2 (diffCert_append m51d5check3 (show allDiffCerts m51M m51em m51bm5 m51EFast m51K5 [] = true from rfl)))))

theorem m51d5rowmap : m51d5rows.map Prod.fst = m51O5.values := by decide

theorem m51d5 : diffRows m51ev (m51O 5).values (m51O 5).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket5 m51d5checks
  rw [m51d5rowmap] at h
  exact h

end JSP000780.Finite
