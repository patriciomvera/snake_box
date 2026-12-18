import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p296_0 : List Key := [(2992964608521982091, 0, 22, 55)]
theorem checked296_0 : p296_0.all (fun (_,x,y,z) => !possible 2992964608521982091 x y z) = true := by decide +kernel
def p296_1 : List Key := [(2992964608521982091, 0, 55, 22), (2992964608521982091, 22, 0, 48)]
theorem checked296_1 : p296_1.all (fun (_,x,y,z) => !possible 2992964608521982091 x y z) = true := by decide +kernel
def p296_2 : List Key := [(2992964608521982091, 22, 48, 0), (2992964608521982091, 48, 22, 55)]
theorem checked296_2 : p296_2.all (fun (_,x,y,z) => !possible 2992964608521982091 x y z) = true := by decide +kernel
def p296_3 : List Key := [(2992964608521982091, 48, 55, 22), (2992964608521982091, 55, 0, 48)]
theorem checked296_3 : p296_3.all (fun (_,x,y,z) => !possible 2992964608521982091 x y z) = true := by decide +kernel
def p296_4 : List Key := [(2992964608521982091, 55, 48, 0)]
theorem checked296_4 : p296_4.all (fun (_,x,y,z) => !possible 2992964608521982091 x y z) = true := by decide +kernel
theorem pass296 : accepted 2992964608521982091 2378223259180126347 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2992964608521982091 2378223259180126347 = p296_0 ++ p296_1 ++ p296_2 ++ p296_3 ++ p296_4 from by decide +kernel]
  simp only [List.all_append,checked296_0,checked296_1,checked296_2,checked296_3,checked296_4,Bool.and_self]
theorem donor296 {s x y z : Nat} (mark : Marked 24 s 2992964608521982091 x y z) :
    LightExcluded s 24 2992964608521982091 x y z := applyCheck pass296 mark
#print axioms donor296
end C24Far
