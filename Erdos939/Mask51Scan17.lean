module
public import Erdos939.Mask51Bucket17
public import Erdos939.Mask51D17C0
public import Erdos939.Mask51D17C1
public import Erdos939.Mask51D17C2
public import Erdos939.Mask51D17C3
public import Erdos939.Mask51D17C4

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d17rows : List (Nat × List Nat) := [m51d17rows0, m51d17rows1, m51d17rows2, m51d17rows3, m51d17rows4].flatten

theorem m51d17checks : allDiffCerts m51M m51em m51bm17 m51EFast m51K17 m51d17rows = true := by
  exact (diffCert_append m51d17check0 (diffCert_append m51d17check1 (diffCert_append m51d17check2 (diffCert_append m51d17check3 (diffCert_append m51d17check4 (show allDiffCerts m51M m51em m51bm17 m51EFast m51K17 [] = true from rfl))))))

theorem m51d17rowmap : m51d17rows.map Prod.fst = m51O17.values := by decide

theorem m51d17 : diffRows m51ev (m51O 17).values (m51O 17).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket17 m51d17checks
  rw [m51d17rowmap] at h
  exact h

end JSP000780.Finite
