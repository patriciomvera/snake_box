import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p216_0 : List Key := [(1282151728380420235, 0, 34, 41), (1282151728380420235, 0, 41, 34), (1282151728380420235, 34, 0, 37)]
theorem checked216_0 : p216_0.all (fun (_,x,y,z) => !possible 1282151728380420235 x y z) = true := by decide +kernel
def p216_1 : List Key := [(1282151728380420235, 34, 37, 0), (1282151728380420235, 37, 34, 41)]
theorem checked216_1 : p216_1.all (fun (_,x,y,z) => !possible 1282151728380420235 x y z) = true := by decide +kernel
def p216_2 : List Key := [(1282151728380420235, 37, 41, 34), (1282151728380420235, 41, 0, 37), (1282151728380420235, 41, 37, 0)]
theorem checked216_2 : p216_2.all (fun (_,x,y,z) => !possible 1282151728380420235 x y z) = true := by decide +kernel
theorem pass216 : accepted 1282151728380420235 1282136318037762187 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282151728380420235 1282136318037762187 = p216_0 ++ p216_1 ++ p216_2 from by decide +kernel]
  simp only [List.all_append,checked216_0,checked216_1,checked216_2,Bool.and_self]
theorem donor216 {s x y z : Nat} (mark : Marked 24 s 1282151728380420235 x y z) :
    LightExcluded s 24 1282151728380420235 x y z := applyCheck pass216 mark
#print axioms donor216
end C24Far
