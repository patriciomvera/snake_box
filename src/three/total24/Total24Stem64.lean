import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root256 : State × Nat := (⟨44,923043808358437888,3458782108690972811,6⟩,922972271383151616)
def list256 : List Nat := []
theorem cover256 : (collect 15 root256.1 root256.2).all list256.contains = true := by
  decide +kernel
#print axioms cover256
def root257 : State × Nat := (⟨56,4962225117319140352,2522015794011865227,6⟩,4673712166662312960)
def list257 : List Nat := []
theorem cover257 : (collect 15 root257.1 root257.2).all list257.contains = true := by
  decide +kernel
#print axioms cover257
def root258 : State × Nat := (⟨59,4962225117319140352,3026418952277360779,6⟩,4671734145260721152)
def list258 : List Nat := []
theorem cover258 : (collect 15 root258.1 root258.2).all list258.contains = true := by
  decide +kernel
#print axioms cover258
def root259 : State × Nat := (⟨49,4962225117319140352,2450521149927358603,6⟩,4959691842528744448)
def list259 : List Nat := []
theorem cover259 : (collect 15 root259.1 root259.2).all list259.contains = true := by
  decide +kernel
#print axioms cover259
end C24
