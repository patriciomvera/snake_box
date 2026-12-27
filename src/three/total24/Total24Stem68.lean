import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root272 : State × Nat := (⟨42,8358535171845132288,4400395355275,6⟩,8358454890316435456)
def list272 : List Nat := [129248075501835403, 255973387672786059, 255973387674883211, 264883829906379915, 264901284387132555, 264901284653470859, 264945402557535371, 264980449488573579, 1282169580107633803, 2435081189110879371, 2498686699829236875, 2561814197863224459, 2561814197865321611, 4876587028200854667, 4876587165637710987]
theorem cover272 : (collect 15 root272.1 root272.2).all list272.contains = true := by
  decide +kernel
#print axioms cover272
def root273 : State × Nat := (⟨56,3673665659472973824,360287972538482827,6⟩,2376346392301932544)
def list273 : List Nat := []
theorem cover273 : (collect 15 root273.1 root273.2).all list273.contains = true := by
  decide +kernel
#print axioms cover273
def root274 : State × Nat := (⟨62,3673665659472973824,4899916396927942795,6⟩,2502659387612467200)
def list274 : List Nat := []
theorem cover274 : (collect 15 root274.1 root274.2).all list274.contains = true := by
  decide +kernel
#print axioms cover274
def root275 : State × Nat := (⟨50,3673665659472973824,289356278407397515,6⟩,3653117968993226752)
def list275 : List Nat := []
theorem cover275 : (collect 15 root275.1 root275.2).all list275.contains = true := by
  decide +kernel
#print axioms cover275
end C24
