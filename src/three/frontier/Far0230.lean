import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p230_0 : List Key := [(1282182583424173195, 0, 34, 43)]
theorem checked230_0 : p230_0.all (fun (_,x,y,z) => !possible 1282182583424173195 x y z) = true := by decide +kernel
def p230_1 : List Key := [(1282182583424173195, 0, 43, 34), (1282182583424173195, 20, 34, 43)]
theorem checked230_1 : p230_1.all (fun (_,x,y,z) => !possible 1282182583424173195 x y z) = true := by decide +kernel
def p230_2 : List Key := [(1282182583424173195, 20, 43, 34)]
theorem checked230_2 : p230_2.all (fun (_,x,y,z) => !possible 1282182583424173195 x y z) = true := by decide +kernel
def p230_3 : List Key := [(1282182583424173195, 34, 0, 20)]
theorem checked230_3 : p230_3.all (fun (_,x,y,z) => !possible 1282182583424173195 x y z) = true := by decide +kernel
def p230_4 : List Key := [(1282182583424173195, 34, 20, 0), (1282182583424173195, 43, 0, 20)]
theorem checked230_4 : p230_4.all (fun (_,x,y,z) => !possible 1282182583424173195 x y z) = true := by decide +kernel
def p230_5 : List Key := [(1282182583424173195, 43, 20, 0)]
theorem checked230_5 : p230_5.all (fun (_,x,y,z) => !possible 1282182583424173195 x y z) = true := by decide +kernel
theorem pass230 : accepted 1282182583424173195 774947979 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282182583424173195 774947979 = p230_0 ++ p230_1 ++ p230_2 ++ p230_3 ++ p230_4 ++ p230_5 from by decide +kernel]
  simp only [List.all_append,checked230_0,checked230_1,checked230_2,checked230_3,checked230_4,checked230_5,Bool.and_self]
theorem donor230 {s x y z : Nat} (mark : Marked 24 s 1282182583424173195 x y z) :
    LightExcluded s 24 1282182583424173195 x y z := applyCheck pass230 mark
#print axioms donor230
end C24Far
