import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root200 : State × Nat := (⟨52,1076201380007642112,1157425107723911307,6⟩,1048898238547231744)
def list200 : List Nat := []
theorem cover200 : (collect 15 root200.1 root200.2).all list200.contains = true := by
  decide +kernel
#print axioms cover200
def root201 : State × Nat := (⟨44,1076201380007642112,1152939100282585227,6⟩,1076094658660271104)
def list201 : List Nat := []
theorem cover201 : (collect 15 root201.1 root201.2).all list201.contains = true := by
  decide +kernel
#print axioms cover201
def root202 : State × Nat := (⟨25,4251256709457121280,3338698891,5⟩,4107141521381265408)
def list202 : List Nat := []
theorem cover202 : (collect 15 root202.1 root202.2).all list202.contains = true := by
  decide +kernel
#print axioms cover202
def root203 : State × Nat := (⟨56,4251256709457121280,72057597343072395,6⟩,2953937442286080000)
def list203 : List Nat := []
theorem cover203 : (collect 15 root203.1 root203.2).all list203.contains = true := by
  decide +kernel
#print axioms cover203
end C24
