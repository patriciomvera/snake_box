import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p207_0 : List Key := [(1271455680339943563, 0, 41, 55), (1271455680339943563, 0, 55, 41), (1271455680339943563, 20, 41, 55), (1271455680339943563, 20, 55, 41), (1271455680339943563, 41, 0, 20)]
theorem checked207_0 : p207_0.all (fun (_,x,y,z) => !possible 1271455680339943563 x y z) = true := by decide +kernel
def p207_1 : List Key := [(1271455680339943563, 41, 20, 0), (1271455680339943563, 55, 0, 20)]
theorem checked207_1 : p207_1.all (fun (_,x,y,z) => !possible 1271455680339943563 x y z) = true := by decide +kernel
def p207_2 : List Key := [(1271455680339943563, 55, 20, 0)]
theorem checked207_2 : p207_2.all (fun (_,x,y,z) => !possible 1271455680339943563 x y z) = true := by decide +kernel
theorem pass207 : accepted 1271455680339943563 1850777739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1271455680339943563 1850777739 = p207_0 ++ p207_1 ++ p207_2 from by decide +kernel]
  simp only [List.all_append,checked207_0,checked207_1,checked207_2,Bool.and_self]
theorem donor207 {s x y z : Nat} (mark : Marked 24 s 1271455680339943563 x y z) :
    LightExcluded s 24 1271455680339943563 x y z := applyCheck pass207 mark
#print axioms donor207
end C24Far
