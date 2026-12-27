import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p238_0 : List Key := [(1750556944557458571, 0, 48, 60), (1750556944557458571, 0, 60, 48)]
theorem checked238_0 : p238_0.all (fun (_,x,y,z) => !possible 1750556944557458571 x y z) = true := by decide +kernel
def p238_1 : List Key := [(1750556944557458571, 34, 48, 60)]
theorem checked238_1 : p238_1.all (fun (_,x,y,z) => !possible 1750556944557458571 x y z) = true := by decide +kernel
def p238_2 : List Key := [(1750556944557458571, 34, 60, 48)]
theorem checked238_2 : p238_2.all (fun (_,x,y,z) => !possible 1750556944557458571 x y z) = true := by decide +kernel
def p238_3 : List Key := [(1750556944557458571, 48, 0, 34)]
theorem checked238_3 : p238_3.all (fun (_,x,y,z) => !possible 1750556944557458571 x y z) = true := by decide +kernel
def p238_4 : List Key := [(1750556944557458571, 48, 34, 0)]
theorem checked238_4 : p238_4.all (fun (_,x,y,z) => !possible 1750556944557458571 x y z) = true := by decide +kernel
def p238_5 : List Key := [(1750556944557458571, 60, 0, 34), (1750556944557458571, 60, 34, 0)]
theorem checked238_5 : p238_5.all (fun (_,x,y,z) => !possible 1750556944557458571 x y z) = true := by decide +kernel
theorem pass238 : accepted 1750556944557458571 18014691228959883 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1750556944557458571 18014691228959883 = p238_0 ++ p238_1 ++ p238_2 ++ p238_3 ++ p238_4 ++ p238_5 from by decide +kernel]
  simp only [List.all_append,checked238_0,checked238_1,checked238_2,checked238_3,checked238_4,checked238_5,Bool.and_self]
theorem donor238 {s x y z : Nat} (mark : Marked 24 s 1750556944557458571 x y z) :
    LightExcluded s 24 1750556944557458571 x y z := applyCheck pass238 mark
#print axioms donor238
end C24Far
