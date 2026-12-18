import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p88_0 : List Key := [(263755746042499211, 0, 43, 51), (263755746042499211, 0, 51, 43), (263755746042499211, 43, 0, 48), (263755746042499211, 43, 48, 0)]
theorem checked88_0 : p88_0.all (fun (_,x,y,z) => !possible 263755746042499211 x y z) = true := by decide +kernel
def p88_1 : List Key := [(263755746042499211, 48, 43, 51)]
theorem checked88_1 : p88_1.all (fun (_,x,y,z) => !possible 263755746042499211 x y z) = true := by decide +kernel
def p88_2 : List Key := [(263755746042499211, 48, 51, 43)]
theorem checked88_2 : p88_2.all (fun (_,x,y,z) => !possible 263755746042499211 x y z) = true := by decide +kernel
def p88_3 : List Key := [(263755746042499211, 51, 0, 48)]
theorem checked88_3 : p88_3.all (fun (_,x,y,z) => !possible 263755746042499211 x y z) = true := by decide +kernel
def p88_4 : List Key := [(263755746042499211, 51, 48, 0)]
theorem checked88_4 : p88_4.all (fun (_,x,y,z) => !possible 263755746042499211 x y z) = true := by decide +kernel
theorem pass88 : accepted 263755746042499211 216454257599369355 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263755746042499211 216454257599369355 = p88_0 ++ p88_1 ++ p88_2 ++ p88_3 ++ p88_4 from by decide +kernel]
  simp only [List.all_append,checked88_0,checked88_1,checked88_2,checked88_3,checked88_4,Bool.and_self]
theorem donor88 {s x y z : Nat} (mark : Marked 24 s 263755746042499211 x y z) :
    LightExcluded s 24 263755746042499211 x y z := applyCheck pass88 mark
#print axioms donor88
end C24Far
