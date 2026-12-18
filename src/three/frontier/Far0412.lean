import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p412_0 : List Key := [(5281414150855107723, 0, 10, 41), (5281414150855107723, 0, 41, 10)]
theorem checked412_0 : p412_0.all (fun (_,x,y,z) => !possible 5281414150855107723 x y z) = true := by decide +kernel
def p412_1 : List Key := [(5281414150855107723, 10, 0, 37), (5281414150855107723, 10, 37, 0)]
theorem checked412_1 : p412_1.all (fun (_,x,y,z) => !possible 5281414150855107723 x y z) = true := by decide +kernel
def p412_2 : List Key := [(5281414150855107723, 37, 10, 41), (5281414150855107723, 37, 41, 10)]
theorem checked412_2 : p412_2.all (fun (_,x,y,z) => !possible 5281414150855107723 x y z) = true := by decide +kernel
def p412_3 : List Key := [(5281414150855107723, 41, 0, 37), (5281414150855107723, 41, 37, 0)]
theorem checked412_3 : p412_3.all (fun (_,x,y,z) => !possible 5281414150855107723 x y z) = true := by decide +kernel
theorem pass412 : accepted 5281414150855107723 4629788584569774219 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5281414150855107723 4629788584569774219 = p412_0 ++ p412_1 ++ p412_2 ++ p412_3 from by decide +kernel]
  simp only [List.all_append,checked412_0,checked412_1,checked412_2,checked412_3,Bool.and_self]
theorem donor412 {s x y z : Nat} (mark : Marked 24 s 5281414150855107723 x y z) :
    LightExcluded s 24 5281414150855107723 x y z := applyCheck pass412 mark
#print axioms donor412
end C24Far
