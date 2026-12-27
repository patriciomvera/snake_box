import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p416_0 : List Key := [(5288153057468658827, 0, 10, 36), (5288153057468658827, 0, 36, 10), (5288153057468658827, 10, 0, 46)]
theorem checked416_0 : p416_0.all (fun (_,x,y,z) => !possible 5288153057468658827 x y z) = true := by decide +kernel
def p416_1 : List Key := [(5288153057468658827, 10, 46, 0), (5288153057468658827, 36, 0, 46), (5288153057468658827, 36, 46, 0)]
theorem checked416_1 : p416_1.all (fun (_,x,y,z) => !possible 5288153057468658827 x y z) = true := by decide +kernel
def p416_2 : List Key := [(5288153057468658827, 46, 10, 36), (5288153057468658827, 46, 36, 10)]
theorem checked416_2 : p416_2.all (fun (_,x,y,z) => !possible 5288153057468658827 x y z) = true := by decide +kernel
theorem pass416 : accepted 5288153057468658827 4629770785954771083 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5288153057468658827 4629770785954771083 = p416_0 ++ p416_1 ++ p416_2 from by decide +kernel]
  simp only [List.all_append,checked416_0,checked416_1,checked416_2,Bool.and_self]
theorem donor416 {s x y z : Nat} (mark : Marked 24 s 5288153057468658827 x y z) :
    LightExcluded s 24 5288153057468658827 x y z := applyCheck pass416 mark
#print axioms donor416
end C24Far
