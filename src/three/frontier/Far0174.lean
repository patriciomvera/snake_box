import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p174_0 : List Key := [(696100193981219979, 0, 38, 48), (696100193981219979, 0, 48, 38), (696100193981219979, 25, 38, 48), (696100193981219979, 25, 48, 38)]
theorem checked174_0 : p174_0.all (fun (_,x,y,z) => !possible 696100193981219979 x y z) = true := by decide +kernel
def p174_1 : List Key := [(696100193981219979, 38, 0, 25), (696100193981219979, 38, 25, 0), (696100193981219979, 48, 0, 25), (696100193981219979, 48, 25, 0)]
theorem checked174_1 : p174_1.all (fun (_,x,y,z) => !possible 696100193981219979 x y z) = true := by decide +kernel
theorem pass174 : accepted 696100193981219979 911525003 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 696100193981219979 911525003 = p174_0 ++ p174_1 from by decide +kernel]
  simp only [List.all_append,checked174_0,checked174_1,Bool.and_self]
theorem donor174 {s x y z : Nat} (mark : Marked 24 s 696100193981219979 x y z) :
    LightExcluded s 24 696100193981219979 x y z := applyCheck pass174 mark
#print axioms donor174
end C24Far
