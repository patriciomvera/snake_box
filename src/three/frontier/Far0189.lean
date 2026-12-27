import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p189_0 : List Key := [(1210129388389056651, 0, 48, 60)]
theorem checked189_0 : p189_0.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
def p189_1 : List Key := [(1210129388389056651, 0, 60, 48)]
theorem checked189_1 : p189_1.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
def p189_2 : List Key := [(1210129388389056651, 20, 48, 60)]
theorem checked189_2 : p189_2.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
def p189_3 : List Key := [(1210129388389056651, 20, 60, 48)]
theorem checked189_3 : p189_3.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
def p189_4 : List Key := [(1210129388389056651, 48, 0, 20)]
theorem checked189_4 : p189_4.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
def p189_5 : List Key := [(1210129388389056651, 48, 20, 0)]
theorem checked189_5 : p189_5.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
def p189_6 : List Key := [(1210129388389056651, 60, 0, 20)]
theorem checked189_6 : p189_6.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
def p189_7 : List Key := [(1210129388389056651, 60, 20, 0)]
theorem checked189_7 : p189_7.all (fun (_,x,y,z) => !possible 1210129388389056651 x y z) = true := by decide +kernel
theorem pass189 : accepted 1210129388389056651 1731248267 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1210129388389056651 1731248267 = p189_0 ++ p189_1 ++ p189_2 ++ p189_3 ++ p189_4 ++ p189_5 ++ p189_6 ++ p189_7 from by decide +kernel]
  simp only [List.all_append,checked189_0,checked189_1,checked189_2,checked189_3,checked189_4,checked189_5,checked189_6,checked189_7,Bool.and_self]
theorem donor189 {s x y z : Nat} (mark : Marked 24 s 1210129388389056651 x y z) :
    LightExcluded s 24 1210129388389056651 x y z := applyCheck pass189 mark
#print axioms donor189
end C24Far
