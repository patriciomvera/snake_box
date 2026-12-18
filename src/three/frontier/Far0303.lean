import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p303_0 : List Key := [(3001969470778691723, 0, 34, 36), (3001969470778691723, 0, 36, 34)]
theorem checked303_0 : p303_0.all (fun (_,x,y,z) => !possible 3001969470778691723 x y z) = true := by decide +kernel
def p303_1 : List Key := [(3001969470778691723, 34, 0, 48)]
theorem checked303_1 : p303_1.all (fun (_,x,y,z) => !possible 3001969470778691723 x y z) = true := by decide +kernel
def p303_2 : List Key := [(3001969470778691723, 34, 48, 0)]
theorem checked303_2 : p303_2.all (fun (_,x,y,z) => !possible 3001969470778691723 x y z) = true := by decide +kernel
def p303_3 : List Key := [(3001969470778691723, 36, 0, 48)]
theorem checked303_3 : p303_3.all (fun (_,x,y,z) => !possible 3001969470778691723 x y z) = true := by decide +kernel
def p303_4 : List Key := [(3001969470778691723, 36, 48, 0)]
theorem checked303_4 : p303_4.all (fun (_,x,y,z) => !possible 3001969470778691723 x y z) = true := by decide +kernel
def p303_5 : List Key := [(3001969470778691723, 48, 34, 36)]
theorem checked303_5 : p303_5.all (fun (_,x,y,z) => !possible 3001969470778691723 x y z) = true := by decide +kernel
def p303_6 : List Key := [(3001969470778691723, 48, 36, 34)]
theorem checked303_6 : p303_6.all (fun (_,x,y,z) => !possible 3001969470778691723 x y z) = true := by decide +kernel
theorem pass303 : accepted 3001969470778691723 3001969110001438859 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 3001969470778691723 3001969110001438859 = p303_0 ++ p303_1 ++ p303_2 ++ p303_3 ++ p303_4 ++ p303_5 ++ p303_6 from by decide +kernel]
  simp only [List.all_append,checked303_0,checked303_1,checked303_2,checked303_3,checked303_4,checked303_5,checked303_6,Bool.and_self]
theorem donor303 {s x y z : Nat} (mark : Marked 24 s 3001969470778691723 x y z) :
    LightExcluded s 24 3001969470778691723 x y z := applyCheck pass303 mark
#print axioms donor303
end C24Far
