import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p55_0 : List Key := [(129387437020696779, 0, 36, 54)]
theorem checked55_0 : p55_0.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
def p55_1 : List Key := [(129387437020696779, 0, 54, 36)]
theorem checked55_1 : p55_1.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
def p55_2 : List Key := [(129387437020696779, 18, 36, 54)]
theorem checked55_2 : p55_2.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
def p55_3 : List Key := [(129387437020696779, 18, 54, 36)]
theorem checked55_3 : p55_3.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
def p55_4 : List Key := [(129387437020696779, 36, 0, 18)]
theorem checked55_4 : p55_4.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
def p55_5 : List Key := [(129387437020696779, 36, 18, 0)]
theorem checked55_5 : p55_5.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
def p55_6 : List Key := [(129387437020696779, 54, 0, 18)]
theorem checked55_6 : p55_6.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
def p55_7 : List Key := [(129387437020696779, 54, 18, 0)]
theorem checked55_7 : p55_7.all (fun (_,x,y,z) => !possible 129387437020696779 x y z) = true := by decide +kernel
theorem pass55 : accepted 129387437020696779 1040470219 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 129387437020696779 1040470219 = p55_0 ++ p55_1 ++ p55_2 ++ p55_3 ++ p55_4 ++ p55_5 ++ p55_6 ++ p55_7 from by decide +kernel]
  simp only [List.all_append,checked55_0,checked55_1,checked55_2,checked55_3,checked55_4,checked55_5,checked55_6,checked55_7,Bool.and_self]
theorem donor55 {s x y z : Nat} (mark : Marked 24 s 129387437020696779 x y z) :
    LightExcluded s 24 129387437020696779 x y z := applyCheck pass55 mark
#print axioms donor55
end C24Far
