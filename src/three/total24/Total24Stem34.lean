import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root136 : State × Nat := (⟨55,3110649460925136896,4665729215029624971,6⟩,3099390461856710656)
def list136 : List Nat := [4740933835274895499, 4740951290021986443]
theorem cover136 : (collect 15 root136.1 root136.2).all list136.contains = true := by
  decide +kernel
#print axioms cover136
def root137 : State × Nat := (⟨52,3110649460925136896,4634204017638031499,6⟩,3101360717973159936)
def list137 : List Nat := []
theorem cover137 : (collect 15 root137.1 root137.2).all list137.contains = true := by
  decide +kernel
#print axioms cover137
def root138 : State × Nat := (⟨50,3110649460925136896,4630826317917503627,6⟩,3108116168954609664)
def list138 : List Nat := []
theorem cover138 : (collect 15 root138.1 root138.2).all list138.contains = true := by
  decide +kernel
#print axioms cover138
def root139 : State × Nat := (⟨38,3110649460925136896,4629700692888567947,6⟩,3110649375025790976)
def list139 : List Nat := [5281353953747189899, 5281361650211143819, 5281379104958234763, 5281381389880574091, 5288134503996637323]
theorem cover139 : (collect 15 root139.1 root139.2).all list139.contains = true := by
  decide +kernel
#print axioms cover139
end C24
