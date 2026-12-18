import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p96_0 : List Key := [(263801790608475275, 0, 51, 53), (263801790608475275, 0, 53, 51)]
theorem checked96_0 : p96_0.all (fun (_,x,y,z) => !possible 263801790608475275 x y z) = true := by decide +kernel
def p96_1 : List Key := [(263801790608475275, 48, 51, 53)]
theorem checked96_1 : p96_1.all (fun (_,x,y,z) => !possible 263801790608475275 x y z) = true := by decide +kernel
def p96_2 : List Key := [(263801790608475275, 48, 53, 51)]
theorem checked96_2 : p96_2.all (fun (_,x,y,z) => !possible 263801790608475275 x y z) = true := by decide +kernel
def p96_3 : List Key := [(263801790608475275, 51, 0, 48)]
theorem checked96_3 : p96_3.all (fun (_,x,y,z) => !possible 263801790608475275 x y z) = true := by decide +kernel
def p96_4 : List Key := [(263801790608475275, 51, 48, 0)]
theorem checked96_4 : p96_4.all (fun (_,x,y,z) => !possible 263801790608475275 x y z) = true := by decide +kernel
def p96_5 : List Key := [(263801790608475275, 53, 0, 48)]
theorem checked96_5 : p96_5.all (fun (_,x,y,z) => !possible 263801790608475275 x y z) = true := by decide +kernel
def p96_6 : List Key := [(263801790608475275, 53, 48, 0)]
theorem checked96_6 : p96_6.all (fun (_,x,y,z) => !possible 263801790608475275 x y z) = true := by decide +kernel
theorem pass96 : accepted 263801790608475275 216513994521085067 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 263801790608475275 216513994521085067 = p96_0 ++ p96_1 ++ p96_2 ++ p96_3 ++ p96_4 ++ p96_5 ++ p96_6 from by decide +kernel]
  simp only [List.all_append,checked96_0,checked96_1,checked96_2,checked96_3,checked96_4,checked96_5,checked96_6,Bool.and_self]
theorem donor96 {s x y z : Nat} (mark : Marked 24 s 263801790608475275 x y z) :
    LightExcluded s 24 263801790608475275 x y z := applyCheck pass96 mark
#print axioms donor96
end C24Far
