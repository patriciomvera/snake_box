import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p179_0 : List Key := [(696147353076285579, 0, 41, 42), (696147353076285579, 0, 42, 41)]
theorem checked179_0 : p179_0.all (fun (_,x,y,z) => !possible 696147353076285579 x y z) = true := by decide +kernel
def p179_1 : List Key := [(696147353076285579, 41, 0, 48)]
theorem checked179_1 : p179_1.all (fun (_,x,y,z) => !possible 696147353076285579 x y z) = true := by decide +kernel
def p179_2 : List Key := [(696147353076285579, 41, 48, 0), (696147353076285579, 42, 0, 48)]
theorem checked179_2 : p179_2.all (fun (_,x,y,z) => !possible 696147353076285579 x y z) = true := by decide +kernel
def p179_3 : List Key := [(696147353076285579, 42, 48, 0), (696147353076285579, 48, 41, 42)]
theorem checked179_3 : p179_3.all (fun (_,x,y,z) => !possible 696147353076285579 x y z) = true := by decide +kernel
def p179_4 : List Key := [(696147353076285579, 48, 42, 41)]
theorem checked179_4 : p179_4.all (fun (_,x,y,z) => !possible 696147353076285579 x y z) = true := by decide +kernel
theorem pass179 : accepted 696147353076285579 696087618671132811 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 696147353076285579 696087618671132811 = p179_0 ++ p179_1 ++ p179_2 ++ p179_3 ++ p179_4 from by decide +kernel]
  simp only [List.all_append,checked179_0,checked179_1,checked179_2,checked179_3,checked179_4,Bool.and_self]
theorem donor179 {s x y z : Nat} (mark : Marked 24 s 696147353076285579 x y z) :
    LightExcluded s 24 696147353076285579 x y z := applyCheck pass179 mark
#print axioms donor179
end C24Far
