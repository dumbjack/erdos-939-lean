module
public import Erdos939.Mask51Bucket3
public import Erdos939.Mask51Bucket29
public import Erdos939.Mask51S3C0
public import Erdos939.Mask51S3C1
public import Erdos939.Mask51S3C2
public import Erdos939.Mask51S3C3
public import Erdos939.Mask51D3C0
public import Erdos939.Mask51D3C1
public import Erdos939.Mask51D3C2
public import Erdos939.Mask51D3C3

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def m51s3rows : List (Nat × List Nat) := [m51s3rows0, m51s3rows1, m51s3rows2, m51s3rows3].flatten

theorem m51s3checks : allSumCerts m51M m51em m51bm29 m51EFast m51K29 m51s3rows = true := by
  exact (sumCert_append m51s3check0 (sumCert_append m51s3check1 (sumCert_append m51s3check2 (sumCert_append m51s3check3 (show allSumCerts m51M m51em m51bm29 m51EFast m51K29 [] = true from rfl)))))

theorem m51s3rowmap : m51s3rows.map Prod.fst = m51O3.values := by decide

theorem m51s3 : sumRows m51ev (m51O 3).values (m51O 29).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m51M) m51bucket29 m51s3checks
  rw [m51s3rowmap] at h
  exact h

def m51d3rows : List (Nat × List Nat) := [m51d3rows0, m51d3rows1, m51d3rows2, m51d3rows3].flatten

theorem m51d3checks : allDiffCerts m51M m51em m51bm3 m51EFast m51K3 m51d3rows = true := by
  exact (diffCert_append m51d3check0 (diffCert_append m51d3check1 (diffCert_append m51d3check2 (diffCert_append m51d3check3 (show allDiffCerts m51M m51em m51bm3 m51EFast m51K3 [] = true from rfl)))))

theorem m51d3rowmap : m51d3rows.map Prod.fst = m51O3.values := by decide

theorem m51d3 : diffRows m51ev (m51O 3).values (m51O 3).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m51M) m51bucket3 m51d3checks
  rw [m51d3rowmap] at h
  exact h

end JSP000780.Finite
