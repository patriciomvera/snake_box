import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p163_0 : List Key := [(669688638055945355, 0, 12, 41), (669688638055945355, 0, 41, 12)]
theorem checked163_0 : p163_0.all (fun (_,x,y,z) => !possible 669688638055945355 x y z) = true := by decide +kernel
def p163_1 : List Key := [(669688638055945355, 12, 0, 59), (669688638055945355, 12, 59, 0)]
theorem checked163_1 : p163_1.all (fun (_,x,y,z) => !possible 669688638055945355 x y z) = true := by decide +kernel
def p163_2 : List Key := [(669688638055945355, 41, 0, 59), (669688638055945355, 41, 59, 0), (669688638055945355, 59, 12, 41)]
theorem checked163_2 : p163_2.all (fun (_,x,y,z) => !possible 669688638055945355 x y z) = true := by decide +kernel
def p163_3 : List Key := [(669688638055945355, 59, 41, 12)]
theorem checked163_3 : p163_3.all (fun (_,x,y,z) => !possible 669688638055945355 x y z) = true := by decide +kernel
theorem pass163 : accepted 669688638055945355 669633662474552459 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 669688638055945355 669633662474552459 = p163_0 ++ p163_1 ++ p163_2 ++ p163_3 from by decide +kernel]
  simp only [List.all_append,checked163_0,checked163_1,checked163_2,checked163_3,Bool.and_self]
theorem donor163 {s x y z : Nat} (mark : Marked 24 s 669688638055945355 x y z) :
    LightExcluded s 24 669688638055945355 x y z := applyCheck pass163 mark
#print axioms donor163
end C24Far
