import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root168 : State × Nat := (⟨56,15347525859092464640,216172782684250251,6⟩,13906091403845567488)
def list168 : List Nat := [269188228044596363]
theorem cover168 : (collect 15 root168.1 root168.2).all list168.contains = true := by
  decide +kernel
#print axioms cover168
def root169 : State × Nat := (⟨59,15347525859092464640,720575940949745803,6⟩,5833662850179269632)
def list169 : List Nat := [11143335068285576331]
theorem cover169 : (collect 15 root169.1 root169.2).all list169.contains = true := by
  decide +kernel
#print axioms cover169
def root170 : State × Nat := (⟨49,15347525859092464640,144678138599743627,6⟩,15335985385047327744)
def list170 : List Nat := []
theorem cover170 : (collect 15 root170.1 root170.2).all list170.contains = true := by
  decide +kernel
#print axioms cover170
def root171 : State × Nat := (⟨41,15347525859092464640,144117387669577867,6⟩,15347515963487814656)
def list171 : List Nat := [1345765056877470859, 5957451075237749899, 5957451075300664459]
theorem cover171 : (collect 15 root171.1 root171.2).all list171.contains = true := by
  decide +kernel
#print axioms cover171
end C24
