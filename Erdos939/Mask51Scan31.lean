module
public import Erdos939.Mask51Bucket31
public import Erdos939.Mask51D31C0
public import Erdos939.Mask51D31C1
public import Erdos939.Mask51D31C2
public import Erdos939.Mask51D31C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d31rows : List (Nat × List Nat) := [m51d31rows0, m51d31rows1, m51d31rows2, m51d31rows3].flatten

theorem m51d31checks : allDiffCerts m51M m51em m51bm31 m51EFast m51K31 m51d31rows = true := by
  exact (diffCert_append m51d31check0 (diffCert_append m51d31check1 (diffCert_append m51d31check2 (diffCert_append m51d31check3 (show allDiffCerts m51M m51em m51bm31 m51EFast m51K31 [] = true from rfl)))))

theorem m51d31rowmap : m51d31rows.map Prod.fst = m51O31.values := by decide

theorem m51d31 : diffRows m51ev (m51O 31).values (m51O 31).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket31 m51d31checks
  rw [m51d31rowmap] at h
  exact h

end JSP000780.Finite
