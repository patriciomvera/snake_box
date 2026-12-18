import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p167_0 : List Key := [(678112132312912011, 0, 34, 51)]
theorem checked167_0 : p167_0.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
def p167_1 : List Key := [(678112132312912011, 0, 51, 34)]
theorem checked167_1 : p167_1.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
def p167_2 : List Key := [(678112132312912011, 34, 0, 48)]
theorem checked167_2 : p167_2.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
def p167_3 : List Key := [(678112132312912011, 34, 48, 0)]
theorem checked167_3 : p167_3.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
def p167_4 : List Key := [(678112132312912011, 48, 34, 51)]
theorem checked167_4 : p167_4.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
def p167_5 : List Key := [(678112132312912011, 48, 51, 34)]
theorem checked167_5 : p167_5.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
def p167_6 : List Key := [(678112132312912011, 51, 0, 48)]
theorem checked167_6 : p167_6.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
def p167_7 : List Key := [(678112132312912011, 51, 48, 0)]
theorem checked167_7 : p167_7.all (fun (_,x,y,z) => !possible 678112132312912011 x y z) = true := by decide +kernel
theorem pass167 : accepted 678112132312912011 81384889422762123 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 678112132312912011 81384889422762123 = p167_0 ++ p167_1 ++ p167_2 ++ p167_3 ++ p167_4 ++ p167_5 ++ p167_6 ++ p167_7 from by decide +kernel]
  simp only [List.all_append,checked167_0,checked167_1,checked167_2,checked167_3,checked167_4,checked167_5,checked167_6,checked167_7,Bool.and_self]
theorem donor167 {s x y z : Nat} (mark : Marked 24 s 678112132312912011 x y z) :
    LightExcluded s 24 678112132312912011 x y z := applyCheck pass167 mark
#print axioms donor167
end C24Far
