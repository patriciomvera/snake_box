import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p236_0 : List Key := [(1750522859696997515, 0, 48, 60)]
theorem checked236_0 : p236_0.all (fun (_,x,y,z) => !possible 1750522859696997515 x y z) = true := by decide +kernel
def p236_1 : List Key := [(1750522859696997515, 0, 60, 48)]
theorem checked236_1 : p236_1.all (fun (_,x,y,z) => !possible 1750522859696997515 x y z) = true := by decide +kernel
def p236_2 : List Key := [(1750522859696997515, 34, 48, 60)]
theorem checked236_2 : p236_2.all (fun (_,x,y,z) => !possible 1750522859696997515 x y z) = true := by decide +kernel
def p236_3 : List Key := [(1750522859696997515, 34, 60, 48)]
theorem checked236_3 : p236_3.all (fun (_,x,y,z) => !possible 1750522859696997515 x y z) = true := by decide +kernel
def p236_4 : List Key := [(1750522859696997515, 48, 0, 34)]
theorem checked236_4 : p236_4.all (fun (_,x,y,z) => !possible 1750522859696997515 x y z) = true := by decide +kernel
def p236_5 : List Key := [(1750522859696997515, 48, 34, 0)]
theorem checked236_5 : p236_5.all (fun (_,x,y,z) => !possible 1750522859696997515 x y z) = true := by decide +kernel
def p236_6 : List Key := [(1750522859696997515, 60, 0, 34), (1750522859696997515, 60, 34, 0)]
theorem checked236_6 : p236_6.all (fun (_,x,y,z) => !possible 1750522859696997515 x y z) = true := by decide +kernel
theorem pass236 : accepted 1750522859696997515 18014691228959883 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1750522859696997515 18014691228959883 = p236_0 ++ p236_1 ++ p236_2 ++ p236_3 ++ p236_4 ++ p236_5 ++ p236_6 from by decide +kernel]
  simp only [List.all_append,checked236_0,checked236_1,checked236_2,checked236_3,checked236_4,checked236_5,checked236_6,Bool.and_self]
theorem donor236 {s x y z : Nat} (mark : Marked 24 s 1750522859696997515 x y z) :
    LightExcluded s 24 1750522859696997515 x y z := applyCheck pass236 mark
#print axioms donor236
end C24Far
