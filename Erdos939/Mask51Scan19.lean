module
public import Erdos939.Mask51Bucket19
public import Erdos939.Mask51D19C0
public import Erdos939.Mask51D19C1
public import Erdos939.Mask51D19C2
public import Erdos939.Mask51D19C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d19rows : List (Nat × List Nat) := [m51d19rows0, m51d19rows1, m51d19rows2, m51d19rows3].flatten

theorem m51d19checks : allDiffCerts m51M m51em m51bm19 m51EFast m51K19 m51d19rows = true := by
  exact (diffCert_append m51d19check0 (diffCert_append m51d19check1 (diffCert_append m51d19check2 (diffCert_append m51d19check3 (show allDiffCerts m51M m51em m51bm19 m51EFast m51K19 [] = true from rfl)))))

theorem m51d19rowmap : m51d19rows.map Prod.fst = m51O19.values := by decide

theorem m51d19 : diffRows m51ev (m51O 19).values (m51O 19).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket19 m51d19checks
  rw [m51d19rowmap] at h
  exact h

end JSP000780.Finite
