import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p234_0 : List Key := [(1282239673976262795, 0, 36, 46)]
theorem checked234_0 : p234_0.all (fun (_,x,y,z) => !possible 1282239673976262795 x y z) = true := by decide +kernel
def p234_1 : List Key := [(1282239673976262795, 0, 46, 36)]
theorem checked234_1 : p234_1.all (fun (_,x,y,z) => !possible 1282239673976262795 x y z) = true := by decide +kernel
def p234_2 : List Key := [(1282239673976262795, 12, 36, 46)]
theorem checked234_2 : p234_2.all (fun (_,x,y,z) => !possible 1282239673976262795 x y z) = true := by decide +kernel
def p234_3 : List Key := [(1282239673976262795, 12, 46, 36)]
theorem checked234_3 : p234_3.all (fun (_,x,y,z) => !possible 1282239673976262795 x y z) = true := by decide +kernel
def p234_4 : List Key := [(1282239673976262795, 36, 0, 12)]
theorem checked234_4 : p234_4.all (fun (_,x,y,z) => !possible 1282239673976262795 x y z) = true := by decide +kernel
def p234_5 : List Key := [(1282239673976262795, 36, 12, 0)]
theorem checked234_5 : p234_5.all (fun (_,x,y,z) => !possible 1282239673976262795 x y z) = true := by decide +kernel
def p234_6 : List Key := [(1282239673976262795, 46, 0, 12), (1282239673976262795, 46, 12, 0)]
theorem checked234_6 : p234_6.all (fun (_,x,y,z) => !possible 1282239673976262795 x y z) = true := by decide +kernel
theorem pass234 : accepted 1282239673976262795 1282118521538777227 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282239673976262795 1282118521538777227 = p234_0 ++ p234_1 ++ p234_2 ++ p234_3 ++ p234_4 ++ p234_5 ++ p234_6 from by decide +kernel]
  simp only [List.all_append,checked234_0,checked234_1,checked234_2,checked234_3,checked234_4,checked234_5,checked234_6,Bool.and_self]
theorem donor234 {s x y z : Nat} (mark : Marked 24 s 1282239673976262795 x y z) :
    LightExcluded s 24 1282239673976262795 x y z := applyCheck pass234 mark
#print axioms donor234
end C24Far
