module
public import Erdos939.CT_0_1_0
public import Erdos939.CT_0_1_1
public import Erdos939.CT_0_1_2
public import Erdos939.CT_0_1_3
public import Erdos939.CT_0_2_0
public import Erdos939.CT_1_1_0
public import Erdos939.CT_1_2_0

@[expose] public section
namespace JSP000780.Finite
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def isG_Sub14 (d : Nat) : Bool := decide (d % 4 = 1)
def badSm_Sub14 : List Nat := [3,7,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,139,151,163,167,179,191,199]
theorem hBadSm_Sub14 : badSm_Sub14.all (fun p => decide (0 < p) && !isG_Sub14 p) = true := by decide
def bt_Sub14_0_17 : KeyTree := KeyTree.node 12612410830437857 307 (KeyTree.node 5635591336401857 251 (KeyTree.node 3770058035208737 227 (KeyTree.node 3511268651017937 223 (KeyTree.node 2814326163139937 211 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty)) (KeyTree.node 4632721688584337 239 (KeyTree.empty) (KeyTree.empty))) (KeyTree.node 7658113001011217 271 (KeyTree.node 6793093634489777 263 (KeyTree.empty) (KeyTree.empty)) (KeyTree.node 9107314810367297 283 (KeyTree.empty) (KeyTree.empty)))) (KeyTree.node 23584267993980977 359 (KeyTree.node 17043413547200897 331 (KeyTree.node 13282693856106737 311 (KeyTree.empty) (KeyTree.empty)) (KeyTree.node 20585551478218817 347 (KeyTree.empty) (KeyTree.empty))) (KeyTree.node 29295535889646017 379 (KeyTree.node 25757805762698897 367 (KeyTree.empty) (KeyTree.empty)) (KeyTree.node 30552004038050897 383 (KeyTree.empty) (KeyTree.empty))))
theorem hSub14_0_17 : coverSubgroup isG_Sub14 badSm_Sub14 bt_Sub14_0_17 cT_0_2_17 cT_0_1_17.values = true := by decide
theorem hSub14_0_25 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty SearchTree.empty cT_0_1_25.values = true := by decide
theorem hSub14_0_41 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_0_2_41 cT_0_1_41.values = true := by decide
theorem hSub14_0_65 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_0_2_65 cT_0_1_65.values = true := by decide
theorem hSub14_0_73 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_0_2_73 cT_0_1_73.values = true := by decide
theorem hSub14_0_89 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_0_2_89 cT_0_1_89.values = true := by decide
theorem hSub14_0_97 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty SearchTree.empty cT_0_1_97.values = true := by decide
theorem hSub14_0_113 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_0_2_113 cT_0_1_113.values = true := by decide
theorem hSub14_0_137 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_0_2_137 cT_0_1_137.values = true := by decide
theorem hSub14_0_185 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_0_2_185 cT_0_1_185.values = true := by decide
def bt_Sub14_1_17 : KeyTree := KeyTree.node 74745776949355217 479 (KeyTree.node 54683903946609857 443 (KeyTree.node 48995217229495697 431 (KeyTree.node 43762356405764897 419 (KeyTree.empty) (KeyTree.empty)) (KeyTree.node 52735453836330737 439 (KeyTree.empty) (KeyTree.empty))) (KeyTree.node 67532391445715297 467 (KeyTree.node 65248205356872977 463 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty))) (KeyTree.node 88033260947205857 499 (KeyTree.node 82522157789675777 491 (KeyTree.node 79865727450377777 487 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty)) (KeyTree.node 106231022663940737 523 (KeyTree.node 90890092856786417 503 (KeyTree.empty) (KeyTree.empty)) (KeyTree.empty)))
theorem hSub14_1_17 : coverSubgroup isG_Sub14 badSm_Sub14 bt_Sub14_1_17 cT_1_2_17 cT_1_1_17.values = true := by decide
theorem hSub14_1_65 : coverSubgroup isG_Sub14 badSm_Sub14 KeyTree.empty cT_1_2_65 cT_1_1_65.values = true := by decide
end JSP000780.Finite
