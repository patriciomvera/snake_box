import Light26
namespace Q7Extend
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p12_0 : List Key := [(14059829242421604555, 0, 27, 62), (14059829242421604555, 0, 62, 27), (14059829242421604555, 27, 0, 37), (14059829242421604555, 27, 37, 0), (14059829242421604555, 37, 27, 62), (14059829242421604555, 37, 62, 27)]
theorem checked12_0 : p12_0.all (fun (_,x,y,z) => !possible 14059829242421604555 x y z) = true := by decide +kernel
def p12_1 : List Key := [(14059829242421604555, 62, 0, 37), (14059829242421604555, 62, 37, 0)]
theorem checked12_1 : p12_1.all (fun (_,x,y,z) => !possible 14059829242421604555 x y z) = true := by decide +kernel
theorem pass12 : accepted 14059829242421604555 4503806325846219 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 14059829242421604555 4503806325846219 = p12_0 ++ p12_1 from by decide +kernel]
  simp only [List.all_append,checked12_0,checked12_1,Bool.and_self]
theorem donor12 {s x y z : Nat} (mark : Marked 26 s 14059829242421604555 x y z) :
    LightExcluded 0 22 14059829242421604555 x y z := applyCheck pass12 mark
#print axioms donor12
end Q7Extend
