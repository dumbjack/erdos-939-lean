module
public import Erdos939.Mask51Bucket25
public import Erdos939.Mask51D25C0
public import Erdos939.Mask51D25C1
public import Erdos939.Mask51D25C2
public import Erdos939.Mask51D25C3
public import Erdos939.Mask51D25C4

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d25rows : List (Nat × List Nat) := [m51d25rows0, m51d25rows1, m51d25rows2, m51d25rows3, m51d25rows4].flatten

theorem m51d25checks : allDiffCerts m51M m51em m51bm25 m51EFast m51K25 m51d25rows = true := by
  exact (diffCert_append m51d25check0 (diffCert_append m51d25check1 (diffCert_append m51d25check2 (diffCert_append m51d25check3 (diffCert_append m51d25check4 (show allDiffCerts m51M m51em m51bm25 m51EFast m51K25 [] = true from rfl))))))

theorem m51d25rowmap : m51d25rows.map Prod.fst = m51O25.values := by decide

theorem m51d25 : diffRows m51ev (m51O 25).values (m51O 25).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket25 m51d25checks
  rw [m51d25rowmap] at h
  exact h

end JSP000780.Finite
