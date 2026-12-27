import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p104_0 : List Key := [(264883829906379915, 0, 12, 22), (264883829906379915, 0, 22, 12), (264883829906379915, 12, 0, 38)]
theorem checked104_0 : p104_0.all (fun (_,x,y,z) => !possible 264883829906379915 x y z) = true := by decide +kernel
def p104_1 : List Key := [(264883829906379915, 12, 38, 0), (264883829906379915, 22, 0, 38), (264883829906379915, 22, 38, 0)]
theorem checked104_1 : p104_1.all (fun (_,x,y,z) => !possible 264883829906379915 x y z) = true := by decide +kernel
def p104_2 : List Key := [(264883829906379915, 38, 12, 22), (264883829906379915, 38, 22, 12)]
theorem checked104_2 : p104_2.all (fun (_,x,y,z) => !possible 264883829906379915 x y z) = true := by decide +kernel
theorem pass104 : accepted 264883829906379915 264883829632697483 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 264883829906379915 264883829632697483 = p104_0 ++ p104_1 ++ p104_2 from by decide +kernel]
  simp only [List.all_append,checked104_0,checked104_1,checked104_2,Bool.and_self]
theorem donor104 {s x y z : Nat} (mark : Marked 24 s 264883829906379915 x y z) :
    LightExcluded s 24 264883829906379915 x y z := applyCheck pass104 mark
#print axioms donor104
end C24Far
