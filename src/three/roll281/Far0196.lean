import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p196_0 : List Key := [(1246153786409403531, 0, 43, 51), (1246153786409403531, 0, 51, 43)]
theorem checked196_0 : p196_0.all (fun (_,x,y,z) => !possible 1246153786409403531 x y z) = true := by decide +kernel
def p196_1 : List Key := [(1246153786409403531, 34, 43, 51)]
theorem checked196_1 : p196_1.all (fun (_,x,y,z) => !possible 1246153786409403531 x y z) = true := by decide +kernel
def p196_2 : List Key := [(1246153786409403531, 34, 51, 43)]
theorem checked196_2 : p196_2.all (fun (_,x,y,z) => !possible 1246153786409403531 x y z) = true := by decide +kernel
def p196_3 : List Key := [(1246153786409403531, 43, 0, 34)]
theorem checked196_3 : p196_3.all (fun (_,x,y,z) => !possible 1246153786409403531 x y z) = true := by decide +kernel
def p196_4 : List Key := [(1246153786409403531, 43, 34, 0)]
theorem checked196_4 : p196_4.all (fun (_,x,y,z) => !possible 1246153786409403531 x y z) = true := by decide +kernel
def p196_5 : List Key := [(1246153786409403531, 51, 0, 34), (1246153786409403531, 51, 34, 0)]
theorem checked196_5 : p196_5.all (fun (_,x,y,z) => !possible 1246153786409403531 x y z) = true := by decide +kernel
theorem pass196 : accepted 1246153786409403531 18014691346400395 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1246153786409403531 18014691346400395 = p196_0 ++ p196_1 ++ p196_2 ++ p196_3 ++ p196_4 ++ p196_5 from by decide +kernel]
  simp only [List.all_append,checked196_0,checked196_1,checked196_2,checked196_3,checked196_4,checked196_5,Bool.and_self]
theorem donor196 {s x y z : Nat} (mark : Marked 24 s 1246153786409403531 x y z) :
    LightExcluded s 24 1246153786409403531 x y z := applyCheck pass196 mark
#print axioms donor196
end C24Far
