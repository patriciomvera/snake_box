import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p101_0 : List Key := [(263845614441504907, 0, 48, 51)]
theorem checked101_0 : p101_0.all (fun (_,x,y,z) => !possible 263845614441504907 x y z) = true := by decide +kernel
def p101_1 : List Key := [(263845614441504907, 0, 51, 48)]
theorem checked101_1 : p101_1.all (fun (_,x,y,z) => !possible 263845614441504907 x y z) = true := by decide +kernel
def p101_2 : List Key := [(263845614441504907, 27, 48, 51)]
theorem checked101_2 : p101_2.all (fun (_,x,y,z) => !possible 263845614441504907 x y z) = true := by decide +kernel
def p101_3 : List Key := [(263845614441504907, 27, 51, 48)]
theorem checked101_3 : p101_3.all (fun (_,x,y,z) => !possible 263845614441504907 x y z) = true := by decide +kernel
def p101_4 : List Key := [(263845614441504907, 48, 0, 27), (263845614441504907, 48, 27, 0), (263845614441504907, 51, 0, 27)]
theorem checked101_4 : p101_4.all (fun (_,x,y,z) => !possible 263845614441504907 x y z) = true := by decide +kernel
def p101_5 : List Key := [(263845614441504907, 51, 27, 0)]
theorem checked101_5 : p101_5.all (fun (_,x,y,z) => !possible 263845614441504907 x y z) = true := by decide +kernel
theorem pass101 : accepted 263845614441504907 1012179083 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263845614441504907 1012179083 = p101_0 ++ p101_1 ++ p101_2 ++ p101_3 ++ p101_4 ++ p101_5 from by decide +kernel]
  simp only [List.all_append,checked101_0,checked101_1,checked101_2,checked101_3,checked101_4,checked101_5,Bool.and_self]
theorem donor101 {s x y z : Nat} (mark : Marked 24 s 263845614441504907 x y z) :
    LightExcluded s 24 263845614441504907 x y z := applyCheck pass101 mark
#print axioms donor101
end C24Far
