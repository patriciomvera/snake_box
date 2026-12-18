import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p113_0 : List Key := [(269293507721577675, 0, 43, 57), (269293507721577675, 0, 57, 43)]
theorem checked113_0 : p113_0.all (fun (_,x,y,z) => !possible 269293507721577675 x y z) = true := by decide +kernel
def p113_1 : List Key := [(269293507721577675, 34, 43, 57)]
theorem checked113_1 : p113_1.all (fun (_,x,y,z) => !possible 269293507721577675 x y z) = true := by decide +kernel
def p113_2 : List Key := [(269293507721577675, 34, 57, 43)]
theorem checked113_2 : p113_2.all (fun (_,x,y,z) => !possible 269293507721577675 x y z) = true := by decide +kernel
def p113_3 : List Key := [(269293507721577675, 43, 0, 34)]
theorem checked113_3 : p113_3.all (fun (_,x,y,z) => !possible 269293507721577675 x y z) = true := by decide +kernel
def p113_4 : List Key := [(269293507721577675, 43, 34, 0)]
theorem checked113_4 : p113_4.all (fun (_,x,y,z) => !possible 269293507721577675 x y z) = true := by decide +kernel
def p113_5 : List Key := [(269293507721577675, 57, 0, 34), (269293507721577675, 57, 34, 0)]
theorem checked113_5 : p113_5.all (fun (_,x,y,z) => !possible 269293507721577675 x y z) = true := by decide +kernel
theorem pass113 : accepted 269293507721577675 52917315956655307 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 269293507721577675 52917315956655307 = p113_0 ++ p113_1 ++ p113_2 ++ p113_3 ++ p113_4 ++ p113_5 from by decide +kernel]
  simp only [List.all_append,checked113_0,checked113_1,checked113_2,checked113_3,checked113_4,checked113_5,Bool.and_self]
theorem donor113 {s x y z : Nat} (mark : Marked 24 s 269293507721577675 x y z) :
    LightExcluded s 24 269293507721577675 x y z := applyCheck pass113 mark
#print axioms donor113
end C24Far
