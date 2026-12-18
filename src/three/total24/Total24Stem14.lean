import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root056 : State × Nat := (⟨56,12897107790491820032,360287971330506955,6⟩,11599788523320778752)
def list056 : List Nat := []
theorem cover056 : (collect 15 root056.1 root056.2).all list056.contains = true := by
  decide +kernel
#print axioms cover056
def root057 : State × Nat := (⟨50,12897107790491820032,289356277199421643,6⟩,12876560100012072960)
def list057 : List Nat := []
theorem cover057 : (collect 15 root057.1 root057.2).all list057.contains = true := by
  decide +kernel
#print axioms cover057
def root058 : State × Nat := (⟨42,12897107790491820032,288234775339090123,6⟩,12897097877707300864)
def list058 : List Nat := []
theorem cover058 : (collect 15 root058.1 root058.2).all list058.contains = true := by
  decide +kernel
#print axioms cover058
def root059 : State × Nat := (⟨61,233975198942240768,16140901065569616075,6⟩,80817626702684160)
def list059 : List Nat := [16221443814365085899]
theorem cover059 : (collect 15 root059.1 root059.2).all list059.contains = true := by
  decide +kernel
#print axioms cover059
end C24
