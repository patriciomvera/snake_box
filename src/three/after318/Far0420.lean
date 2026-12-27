import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p420_0 : List Key := [(5298883468622856331, 0, 55, 62), (5298883468622856331, 0, 62, 55)]
theorem checked420_0 : p420_0.all (fun (_,x,y,z) => !possible 5298883468622856331 x y z) = true := by decide +kernel
def p420_1 : List Key := [(5298883468622856331, 48, 55, 62), (5298883468622856331, 48, 62, 55)]
theorem checked420_1 : p420_1.all (fun (_,x,y,z) => !possible 5298883468622856331 x y z) = true := by decide +kernel
def p420_2 : List Key := [(5298883468622856331, 55, 0, 48), (5298883468622856331, 55, 48, 0)]
theorem checked420_2 : p420_2.all (fun (_,x,y,z) => !possible 5298883468622856331 x y z) = true := by decide +kernel
def p420_3 : List Key := [(5298883468622856331, 62, 0, 48)]
theorem checked420_3 : p420_3.all (fun (_,x,y,z) => !possible 5298883468622856331 x y z) = true := by decide +kernel
def p420_4 : List Key := [(5298883468622856331, 62, 48, 0)]
theorem checked420_4 : p420_4.all (fun (_,x,y,z) => !possible 5298883468622856331 x y z) = true := by decide +kernel
theorem pass420 : accepted 5298883468622856331 72339071790514315 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5298883468622856331 72339071790514315 = p420_0 ++ p420_1 ++ p420_2 ++ p420_3 ++ p420_4 from by decide +kernel]
  simp only [List.all_append,checked420_0,checked420_1,checked420_2,checked420_3,checked420_4,Bool.and_self]
theorem donor420 {s x y z : Nat} (mark : Marked 24 s 5298883468622856331 x y z) :
    LightExcluded s 24 5298883468622856331 x y z := applyCheck pass420 mark
#print axioms donor420
end C24Far
