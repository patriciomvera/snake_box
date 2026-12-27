import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p210_0 : List Key := [(1273777762998460555, 0, 37, 41), (1273777762998460555, 0, 41, 37)]
theorem checked210_0 : p210_0.all (fun (_,x,y,z) => !possible 1273777762998460555 x y z) = true := by decide +kernel
def p210_1 : List Key := [(1273777762998460555, 20, 37, 41)]
theorem checked210_1 : p210_1.all (fun (_,x,y,z) => !possible 1273777762998460555 x y z) = true := by decide +kernel
def p210_2 : List Key := [(1273777762998460555, 20, 41, 37), (1273777762998460555, 37, 0, 20)]
theorem checked210_2 : p210_2.all (fun (_,x,y,z) => !possible 1273777762998460555 x y z) = true := by decide +kernel
def p210_3 : List Key := [(1273777762998460555, 37, 20, 0), (1273777762998460555, 41, 0, 20)]
theorem checked210_3 : p210_3.all (fun (_,x,y,z) => !possible 1273777762998460555 x y z) = true := by decide +kernel
def p210_4 : List Key := [(1273777762998460555, 41, 20, 0)]
theorem checked210_4 : p210_4.all (fun (_,x,y,z) => !possible 1273777762998460555 x y z) = true := by decide +kernel
theorem pass210 : accepted 1273777762998460555 1850777739 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1273777762998460555 1850777739 = p210_0 ++ p210_1 ++ p210_2 ++ p210_3 ++ p210_4 from by decide +kernel]
  simp only [List.all_append,checked210_0,checked210_1,checked210_2,checked210_3,checked210_4,Bool.and_self]
theorem donor210 {s x y z : Nat} (mark : Marked 24 s 1273777762998460555 x y z) :
    LightExcluded s 24 1273777762998460555 x y z := applyCheck pass210 mark
#print axioms donor210
end C24Far
