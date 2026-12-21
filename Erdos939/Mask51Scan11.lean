module
public import Erdos939.Mask51Bucket11
public import Erdos939.Mask51Bucket21
public import Erdos939.Mask51S11C0
public import Erdos939.Mask51S11C1
public import Erdos939.Mask51S11C2
public import Erdos939.Mask51S11C3
public import Erdos939.Mask51D11C0
public import Erdos939.Mask51D11C1
public import Erdos939.Mask51D11C2
public import Erdos939.Mask51D11C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s11rows : List (Nat × List Nat) := [m51s11rows0, m51s11rows1, m51s11rows2, m51s11rows3].flatten

theorem m51s11checks : allSumCerts m51M m51em m51bm21 m51EFast m51K21 m51s11rows = true := by
  exact (sumCert_append m51s11check0 (sumCert_append m51s11check1 (sumCert_append m51s11check2 (sumCert_append m51s11check3 (show allSumCerts m51M m51em m51bm21 m51EFast m51K21 [] = true from rfl)))))

theorem m51s11rowmap : m51s11rows.map Prod.fst = m51O11.values := by decide

theorem m51s11 : sumRows m51ev (m51O 11).values (m51O 21).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket21 m51s11checks
  rw [m51s11rowmap] at h
  exact h

def m51d11rows : List (Nat × List Nat) := [m51d11rows0, m51d11rows1, m51d11rows2, m51d11rows3].flatten

theorem m51d11checks : allDiffCerts m51M m51em m51bm11 m51EFast m51K11 m51d11rows = true := by
  exact (diffCert_append m51d11check0 (diffCert_append m51d11check1 (diffCert_append m51d11check2 (diffCert_append m51d11check3 (show allDiffCerts m51M m51em m51bm11 m51EFast m51K11 [] = true from rfl)))))

theorem m51d11rowmap : m51d11rows.map Prod.fst = m51O11.values := by decide

theorem m51d11 : diffRows m51ev (m51O 11).values (m51O 11).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket11 m51d11checks
  rw [m51d11rowmap] at h
  exact h

end JSP000780.Finite
