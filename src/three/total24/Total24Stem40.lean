import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root160 : State × Nat := (⟨62,10299538232660198400,5764607523839582347,6⟩,769851052400051200)
def list160 : List Nat := [15170946490559668363, 15170954187141062795, 15574300132186038411]
theorem cover160 : (collect 15 root160.1 root160.2).all list160.contains = true := by
  decide +kernel
#print axioms cover160
def root161 : State × Nat := (⟨56,10299538232660198400,1224979099450122379,6⟩,9866910093944292352)
def list161 : List Nat := []
theorem cover161 : (collect 15 root161.1 root161.2).all list161.contains = true := by
  decide +kernel
#print axioms cover161
def root162 : State × Nat := (⟨52,10299538232660198400,1157425105039564939,6⟩,10272235091199788032)
def list162 : List Nat := []
theorem cover162 : (collect 15 root162.1 root162.2).all list162.contains = true := by
  decide +kernel
#print axioms cover162
def root163 : State × Nat := (⟨44,10299538232660198400,1152939097598238859,6⟩,10299466695684916224)
def list163 : List Nat := []
theorem cover163 : (collect 15 root163.1 root163.2).all list163.contains = true := by
  decide +kernel
#print axioms cover163
end C24
