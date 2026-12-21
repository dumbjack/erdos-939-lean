module
public import Erdos939.Ev5Ev1
public import Erdos939.Ev5B6

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def ev5cr_49_111_2 : List (Nat × List Nat) := [(138337083510202863,[89048,110200,166273,218325,423608]),(139596648877600623,[]),(140090517319077423,[181814,296123,336200,391295,549925,781988]),(140512611673659375,[488096,717772,747172]),(142022419157019375,[67389,153388,554336]),(143549379702978543,[728837])]
theorem ev5ch_49_111_2 : allSumCerts 800119 ev5cm1 ev5bm49 ev5cfast1 ev5K49 ev5cr_49_111_2 = true := by decide
end JSP000780.Finite
