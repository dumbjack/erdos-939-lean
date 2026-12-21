module
public import Erdos939.Ev5Ev1
public import Erdos939.Ev5B10

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def ev5cr_73_87_2 : List (Nat × List Nat) := [(129582810570015625,[559195]),(130069157498259913,[]),(130528997989296841,[343907]),(132167195166015625,[]),(133912175085015625,[]),(134426863868415625,[62016,343907]),(138991863060015625,[177665]),(139636835820015625,[]),(140430137301648649,[])]
theorem ev5ch_73_87_2 : allSumCerts 800119 ev5cm1 ev5bm87 ev5cfast1 ev5K87 ev5cr_73_87_2 = true := by decide
end JSP000780.Finite
