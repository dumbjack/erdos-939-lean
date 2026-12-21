module
public import Erdos939.Mask51Bucket29
public import Erdos939.Mask51D29C0
public import Erdos939.Mask51D29C1
public import Erdos939.Mask51D29C2
public import Erdos939.Mask51D29C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d29rows : List (Nat × List Nat) := [m51d29rows0, m51d29rows1, m51d29rows2, m51d29rows3].flatten

theorem m51d29checks : allDiffCerts m51M m51em m51bm29 m51EFast m51K29 m51d29rows = true := by
  exact (diffCert_append m51d29check0 (diffCert_append m51d29check1 (diffCert_append m51d29check2 (diffCert_append m51d29check3 (show allDiffCerts m51M m51em m51bm29 m51EFast m51K29 [] = true from rfl)))))

theorem m51d29rowmap : m51d29rows.map Prod.fst = m51O29.values := by decide

theorem m51d29 : diffRows m51ev (m51O 29).values (m51O 29).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket29 m51d29checks
  rw [m51d29rowmap] at h
  exact h

end JSP000780.Finite
