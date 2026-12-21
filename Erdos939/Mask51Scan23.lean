module
public import Erdos939.Mask51Bucket23
public import Erdos939.Mask51D23C0
public import Erdos939.Mask51D23C1
public import Erdos939.Mask51D23C2
public import Erdos939.Mask51D23C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51d23rows : List (Nat × List Nat) := [m51d23rows0, m51d23rows1, m51d23rows2, m51d23rows3].flatten

theorem m51d23checks : allDiffCerts m51M m51em m51bm23 m51EFast m51K23 m51d23rows = true := by
  exact (diffCert_append m51d23check0 (diffCert_append m51d23check1 (diffCert_append m51d23check2 (diffCert_append m51d23check3 (show allDiffCerts m51M m51em m51bm23 m51EFast m51K23 [] = true from rfl)))))

theorem m51d23rowmap : m51d23rows.map Prod.fst = m51O23.values := by decide

theorem m51d23 : diffRows m51ev (m51O 23).values (m51O 23).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket23 m51d23checks
  rw [m51d23rowmap] at h
  exact h

end JSP000780.Finite
