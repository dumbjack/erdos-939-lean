module
public import Erdos939.Mask51Bucket27
public import Erdos939.Mask51D27C0
public import Erdos939.Mask51D27C1
public import Erdos939.Mask51D27C2
public import Erdos939.Mask51D27C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d27rows : List (Nat × List Nat) := [m51d27rows0, m51d27rows1, m51d27rows2, m51d27rows3].flatten

theorem m51d27checks : allDiffCerts m51M m51em m51bm27 m51EFast m51K27 m51d27rows = true := by
  exact (diffCert_append m51d27check0 (diffCert_append m51d27check1 (diffCert_append m51d27check2 (diffCert_append m51d27check3 (show allDiffCerts m51M m51em m51bm27 m51EFast m51K27 [] = true from rfl)))))

theorem m51d27rowmap : m51d27rows.map Prod.fst = m51O27.values := by decide

theorem m51d27 : diffRows m51ev (m51O 27).values (m51O 27).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket27 m51d27checks
  rw [m51d27rowmap] at h
  exact h

end JSP000780.Finite
