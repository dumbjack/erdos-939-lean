module
public import Erdos939.Mask42Bucket3
public import Erdos939.Mask42Bucket13
public import Erdos939.Mask42S3C0
public import Erdos939.Mask42S3C1
public import Erdos939.Mask42S3C2
public import Erdos939.Mask42S3C3
public import Erdos939.Mask42S3C4
public import Erdos939.Mask42D3C0
public import Erdos939.Mask42D3C1
public import Erdos939.Mask42D3C2
public import Erdos939.Mask42D3C3
public import Erdos939.Mask42D3C4

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s3chunks : List (List (Nat × List Nat)) := [m42s3rows0, m42s3rows1, m42s3rows2, m42s3rows3, m42s3rows4]

def m42s3rows : List (Nat × List Nat) := m42s3chunks.flatten

theorem m42s3checks : allSumCerts m42M m42em m42bm13 m42EFast m42K13 m42s3rows = true := by
  exact (sumCert_append m42s3check0 (sumCert_append m42s3check1 (sumCert_append m42s3check2 (sumCert_append m42s3check3 (sumCert_append m42s3check4 (show allSumCerts m42M m42em m42bm13 m42EFast m42K13 [] = true from rfl))))))

theorem m42s3rowmap : m42s3rows.map Prod.fst = m42O3.values := by decide

theorem m42s3 : sumRows m42ev (m42O 3).values (m42O 13).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket13 m42s3checks
  rw [m42s3rowmap] at h
  exact h

def m42d3chunks : List (List (Nat × List Nat)) := [m42d3rows0, m42d3rows1, m42d3rows2, m42d3rows3, m42d3rows4]

def m42d3rows : List (Nat × List Nat) := m42d3chunks.flatten

theorem m42d3checks : allDiffCerts m42M m42em m42bm3 m42EFast m42K3 m42d3rows = true := by
  exact (diffCert_append m42d3check0 (diffCert_append m42d3check1 (diffCert_append m42d3check2 (diffCert_append m42d3check3 (diffCert_append m42d3check4 (show allDiffCerts m42M m42em m42bm3 m42EFast m42K3 [] = true from rfl))))))

theorem m42d3rowmap : m42d3rows.map Prod.fst = m42O3.values := by decide

theorem m42d3 : diffRows m42ev (m42O 3).values (m42O 3).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket3 m42d3checks
  rw [m42d3rowmap] at h
  exact h

end JSP000780.Finite
