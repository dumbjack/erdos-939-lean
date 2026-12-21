module
public import Erdos939.Mask42Bucket1
public import Erdos939.Mask42Bucket15
public import Erdos939.Mask42S1C0
public import Erdos939.Mask42S1C1
public import Erdos939.Mask42S1C2
public import Erdos939.Mask42S1C3
public import Erdos939.Mask42S1C4
public import Erdos939.Mask42S1C5
public import Erdos939.Mask42S1C6
public import Erdos939.Mask42S1C7
public import Erdos939.Mask42S1C8
public import Erdos939.Mask42S1C9
public import Erdos939.Mask42S1C10
public import Erdos939.Mask42S1C11
public import Erdos939.Mask42S1C12
public import Erdos939.Mask42S1C13
public import Erdos939.Mask42D1C0
public import Erdos939.Mask42D1C1
public import Erdos939.Mask42D1C2
public import Erdos939.Mask42D1C3
public import Erdos939.Mask42D1C4
public import Erdos939.Mask42D1C5
public import Erdos939.Mask42D1C6
public import Erdos939.Mask42D1C7
public import Erdos939.Mask42D1C8
public import Erdos939.Mask42D1C9
public import Erdos939.Mask42D1C10
public import Erdos939.Mask42D1C11
public import Erdos939.Mask42D1C12
public import Erdos939.Mask42D1C13

@[expose] public section

namespace JSP000780.Finite

set_option maxRecDepth 100000

set_option maxHeartbeats 0

set_option exponentiation.threshold 2000000

def m42s1chunks : List (List (Nat × List Nat)) := [m42s1rows0, m42s1rows1, m42s1rows2, m42s1rows3, m42s1rows4, m42s1rows5, m42s1rows6, m42s1rows7, m42s1rows8, m42s1rows9, m42s1rows10, m42s1rows11, m42s1rows12, m42s1rows13]

def m42s1rows : List (Nat × List Nat) := m42s1chunks.flatten

theorem m42s1checks : allSumCerts m42M m42em m42bm15 m42EFast m42K15 m42s1rows = true := by
  exact (sumCert_append m42s1check0 (sumCert_append m42s1check1 (sumCert_append m42s1check2 (sumCert_append m42s1check3 (sumCert_append m42s1check4 (sumCert_append m42s1check5 (sumCert_append m42s1check6 (sumCert_append m42s1check7 (sumCert_append m42s1check8 (sumCert_append m42s1check9 (sumCert_append m42s1check10 (sumCert_append m42s1check11 (sumCert_append m42s1check12 (sumCert_append m42s1check13 (show allSumCerts m42M m42em m42bm15 m42EFast m42K15 [] = true from rfl)))))))))))))))

theorem m42s1rowmap : m42s1rows.map Prod.fst = m42O1.values := by decide

theorem m42s1 : sumRows m42ev (m42O 1).values (m42O 15).values = true := by
  have h := allSumCerts_sound (by decide : 0 < m42M) m42bucket15 m42s1checks
  rw [m42s1rowmap] at h
  exact h

def m42d1chunks : List (List (Nat × List Nat)) := [m42d1rows0, m42d1rows1, m42d1rows2, m42d1rows3, m42d1rows4, m42d1rows5, m42d1rows6, m42d1rows7, m42d1rows8, m42d1rows9, m42d1rows10, m42d1rows11, m42d1rows12, m42d1rows13]

def m42d1rows : List (Nat × List Nat) := m42d1chunks.flatten

theorem m42d1checks : allDiffCerts m42M m42em m42bm1 m42EFast m42K1 m42d1rows = true := by
  exact (diffCert_append m42d1check0 (diffCert_append m42d1check1 (diffCert_append m42d1check2 (diffCert_append m42d1check3 (diffCert_append m42d1check4 (diffCert_append m42d1check5 (diffCert_append m42d1check6 (diffCert_append m42d1check7 (diffCert_append m42d1check8 (diffCert_append m42d1check9 (diffCert_append m42d1check10 (diffCert_append m42d1check11 (diffCert_append m42d1check12 (diffCert_append m42d1check13 (show allDiffCerts m42M m42em m42bm1 m42EFast m42K1 [] = true from rfl)))))))))))))))

theorem m42d1rowmap : m42d1rows.map Prod.fst = m42O1.values := by decide

theorem m42d1 : diffRows m42ev (m42O 1).values (m42O 1).values = true := by
  have h := allDiffCerts_sound (by decide : 0 < m42M) m42bucket1 m42d1checks
  rw [m42d1rowmap] at h
  exact h

end JSP000780.Finite
