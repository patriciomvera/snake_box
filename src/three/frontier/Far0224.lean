import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p224_0 : List Key := [(1282169322411954315, 0, 34, 36)]
theorem checked224_0 : p224_0.all (fun (_,x,y,z) => !possible 1282169322411954315 x y z) = true := by decide +kernel
def p224_1 : List Key := [(1282169322411954315, 0, 36, 34)]
theorem checked224_1 : p224_1.all (fun (_,x,y,z) => !possible 1282169322411954315 x y z) = true := by decide +kernel
def p224_2 : List Key := [(1282169322411954315, 12, 34, 36), (1282169322411954315, 12, 36, 34)]
theorem checked224_2 : p224_2.all (fun (_,x,y,z) => !possible 1282169322411954315 x y z) = true := by decide +kernel
def p224_3 : List Key := [(1282169322411954315, 34, 0, 12), (1282169322411954315, 34, 12, 0)]
theorem checked224_3 : p224_3.all (fun (_,x,y,z) => !possible 1282169322411954315 x y z) = true := by decide +kernel
def p224_4 : List Key := [(1282169322411954315, 36, 0, 12), (1282169322411954315, 36, 12, 0)]
theorem checked224_4 : p224_4.all (fun (_,x,y,z) => !possible 1282169322411954315 x y z) = true := by decide +kernel
theorem pass224 : accepted 1282169322411954315 1282118521538777227 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282169322411954315 1282118521538777227 = p224_0 ++ p224_1 ++ p224_2 ++ p224_3 ++ p224_4 from by decide +kernel]
  simp only [List.all_append,checked224_0,checked224_1,checked224_2,checked224_3,checked224_4,Bool.and_self]
theorem donor224 {s x y z : Nat} (mark : Marked 24 s 1282169322411954315 x y z) :
    LightExcluded s 24 1282169322411954315 x y z := applyCheck pass224 mark
#print axioms donor224
end C24Far
