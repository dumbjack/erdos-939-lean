module
public import Erdos939.CT_0_1_0
public import Erdos939.CT_0_1_1
public import Erdos939.CT_0_1_2
public import Erdos939.CT_0_1_3
public import Erdos939.CT_0_3_0
public import Erdos939.CT_1_1_0
public import Erdos939.CT_1_1_1
public import Erdos939.CT_1_3_0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def isG_Sub138 (d : Nat) : Bool := decide (d % 8 = 1 ∨ d % 8 = 3)
def badSm_Sub138 : List Nat := [5,7,13,23,29,31,37,47,53,61,71,79,101,103,109,127,149,151,157,167,173,181,191,197,199]
theorem hBadSm_Sub138 : badSm_Sub138.all (fun p => decide (0 < p) && !isG_Sub138 p) = true := by decide
def bt_Sub138_0_17 : KeyTree := KeyTree.node 13282693856106737 311 (KeyTree.node 7434533571472097 269 (KeyTree.node 4632721688584337 239 (KeyTree.node 3904689784657217 229 (KeyTree.node 3511268651017937 223 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty)) (KeyTree.node 6793093634489777 263 (KeyTree.empty) (KeyTree.empty))) (KeyTree.node 8359180116679937 277 (KeyTree.node 7658113001011217 271 (KeyTree.empty) (KeyTree.empty)) (KeyTree.node 10464418220155457 293 (KeyTree.empty) (KeyTree.empty)))) (KeyTree.node 27483999636574337 373 (KeyTree.node 23584267993980977 359 (KeyTree.node 21064265239265057 349 (KeyTree.node 14337771532225697 317 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty)) (KeyTree.node 25757805762698897 367 (KeyTree.empty) (KeyTree.empty))) (KeyTree.node 32511949537779137 389 (KeyTree.node 30552004038050897 383 (KeyTree.empty) (KeyTree.empty)) (KeyTree.node 35270095365666017 397 (KeyTree.empty) (KeyTree.empty))))
theorem hSub138_0_17 : coverSubgroup isG_Sub138 badSm_Sub138 bt_Sub138_0_17 cT_0_3_17 cT_0_1_17.values = true := by decide
theorem hSub138_0_33 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_33 cT_0_1_33.values = true := by decide
theorem hSub138_0_41 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_41 cT_0_1_41.values = true := by decide
theorem hSub138_0_57 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_57 cT_0_1_57.values = true := by decide
theorem hSub138_0_73 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_73 cT_0_1_73.values = true := by decide
theorem hSub138_0_89 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty SearchTree.empty cT_0_1_89.values = true := by decide
theorem hSub138_0_97 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty SearchTree.empty cT_0_1_97.values = true := by decide
theorem hSub138_0_113 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_113 cT_0_1_113.values = true := by decide
theorem hSub138_0_137 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty SearchTree.empty cT_0_1_137.values = true := by decide
theorem hSub138_0_153 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_153 cT_0_1_153.values = true := by decide
theorem hSub138_0_177 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_177 cT_0_1_177.values = true := by decide
theorem hSub138_0_201 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_0_3_201 cT_0_1_201.values = true := by decide
def bt_Sub138_1_17 : KeyTree := KeyTree.node 65248205356872977 463 (KeyTree.node 52735453836330737 439 (KeyTree.node 48995217229495697 431 (KeyTree.node 44603916099812417 421 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty)) (KeyTree.node 64128090506131937 461 (KeyTree.empty) (KeyTree.empty))) (KeyTree.node 90890092856786417 503 (KeyTree.node 79865727450377777 487 (KeyTree.node 74745776949355217 479 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty)) (KeyTree.node 95305011092687777 509 (KeyTree.empty) (KeyTree.empty)))
theorem hSub138_1_17 : coverSubgroup isG_Sub138 badSm_Sub138 bt_Sub138_1_17 cT_1_3_17 cT_1_1_17.values = true := by decide
theorem hSub138_1_177 : coverSubgroup isG_Sub138 badSm_Sub138 KeyTree.empty cT_1_3_177 cT_1_1_177.values = true := by decide
end JSP000780.Finite
