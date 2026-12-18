import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p380_0 : List Key := [(5263417621806875787, 0, 56, 62), (5263417621806875787, 0, 62, 56)]
theorem checked380_0 : p380_0.all (fun (_,x,y,z) => !possible 5263417621806875787 x y z) = true := by decide +kernel
def p380_1 : List Key := [(5263417621806875787, 10, 56, 62), (5263417621806875787, 10, 62, 56)]
theorem checked380_1 : p380_1.all (fun (_,x,y,z) => !possible 5263417621806875787 x y z) = true := by decide +kernel
def p380_2 : List Key := [(5263417621806875787, 56, 0, 10)]
theorem checked380_2 : p380_2.all (fun (_,x,y,z) => !possible 5263417621806875787 x y z) = true := by decide +kernel
def p380_3 : List Key := [(5263417621806875787, 56, 10, 0), (5263417621806875787, 62, 0, 10)]
theorem checked380_3 : p380_3.all (fun (_,x,y,z) => !possible 5263417621806875787 x y z) = true := by decide +kernel
def p380_4 : List Key := [(5263417621806875787, 62, 10, 0)]
theorem checked380_4 : p380_4.all (fun (_,x,y,z) => !possible 5263417621806875787 x y z) = true := by decide +kernel
theorem pass380 : accepted 5263417621806875787 3025437835 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5263417621806875787 3025437835 = p380_0 ++ p380_1 ++ p380_2 ++ p380_3 ++ p380_4 from by decide +kernel]
  simp only [List.all_append,checked380_0,checked380_1,checked380_2,checked380_3,checked380_4,Bool.and_self]
theorem donor380 {s x y z : Nat} (mark : Marked 24 s 5263417621806875787 x y z) :
    LightExcluded s 24 5263417621806875787 x y z := applyCheck pass380 mark
#print axioms donor380
end C24Far
