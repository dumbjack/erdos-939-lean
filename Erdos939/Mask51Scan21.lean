module
public import Erdos939.Mask51Bucket21
public import Erdos939.Mask51D21C0
public import Erdos939.Mask51D21C1
public import Erdos939.Mask51D21C2
public import Erdos939.Mask51D21C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d21rows : List (Nat × List Nat) := [m51d21rows0, m51d21rows1, m51d21rows2, m51d21rows3].flatten

theorem m51d21checks : allDiffCerts m51M m51em m51bm21 m51EFast m51K21 m51d21rows = true := by
  exact (diffCert_append m51d21check0 (diffCert_append m51d21check1 (diffCert_append m51d21check2 (diffCert_append m51d21check3 (show allDiffCerts m51M m51em m51bm21 m51EFast m51K21 [] = true from rfl)))))

theorem m51d21rowmap : m51d21rows.map Prod.fst = m51O21.values := by decide

theorem m51d21 : diffRows m51ev (m51O 21).values (m51O 21).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket21 m51d21checks
  rw [m51d21rowmap] at h
  exact h

end JSP000780.Finite
