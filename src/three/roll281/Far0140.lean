import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p140_0 : List Key := [(584126979676344459, 0, 12, 37), (584126979676344459, 0, 37, 12)]
theorem checked140_0 : p140_0.all (fun (_,x,y,z) => !possible 584126979676344459 x y z) = true := by decide +kernel
def p140_1 : List Key := [(584126979676344459, 12, 0, 38), (584126979676344459, 12, 38, 0)]
theorem checked140_1 : p140_1.all (fun (_,x,y,z) => !possible 584126979676344459 x y z) = true := by decide +kernel
def p140_2 : List Key := [(584126979676344459, 37, 0, 38), (584126979676344459, 37, 38, 0)]
theorem checked140_2 : p140_2.all (fun (_,x,y,z) => !possible 584126979676344459 x y z) = true := by decide +kernel
def p140_3 : List Key := [(584126979676344459, 38, 12, 37), (584126979676344459, 38, 37, 12)]
theorem checked140_3 : p140_3.all (fun (_,x,y,z) => !possible 584126979676344459 x y z) = true := by decide +kernel
theorem pass140 : accepted 584126979676344459 584074065679253643 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 584126979676344459 584074065679253643 = p140_0 ++ p140_1 ++ p140_2 ++ p140_3 from by decide +kernel]
  simp only [List.all_append,checked140_0,checked140_1,checked140_2,checked140_3,Bool.and_self]
theorem donor140 {s x y z : Nat} (mark : Marked 24 s 584126979676344459 x y z) :
    LightExcluded s 24 584126979676344459 x y z := applyCheck pass140 mark
#print axioms donor140
end C24Far
