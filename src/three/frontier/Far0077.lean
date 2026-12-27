import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p77_0 : List Key := [(255973387672786059, 0, 12, 21), (255973387672786059, 0, 21, 12)]
theorem checked77_0 : p77_0.all (fun (_,x,y,z) => !possible 255973387672786059 x y z) = true := by decide +kernel
def p77_1 : List Key := [(255973387672786059, 12, 0, 55), (255973387672786059, 12, 55, 0)]
theorem checked77_1 : p77_1.all (fun (_,x,y,z) => !possible 255973387672786059 x y z) = true := by decide +kernel
def p77_2 : List Key := [(255973387672786059, 21, 0, 55), (255973387672786059, 21, 55, 0)]
theorem checked77_2 : p77_2.all (fun (_,x,y,z) => !possible 255973387672786059 x y z) = true := by decide +kernel
def p77_3 : List Key := [(255973387672786059, 55, 12, 21), (255973387672786059, 55, 21, 12)]
theorem checked77_3 : p77_3.all (fun (_,x,y,z) => !possible 255973387672786059 x y z) = true := by decide +kernel
theorem pass77 : accepted 255973387672786059 255973387401200779 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 255973387672786059 255973387401200779 = p77_0 ++ p77_1 ++ p77_2 ++ p77_3 from by decide +kernel]
  simp only [List.all_append,checked77_0,checked77_1,checked77_2,checked77_3,Bool.and_self]
theorem donor77 {s x y z : Nat} (mark : Marked 24 s 255973387672786059 x y z) :
    LightExcluded s 24 255973387672786059 x y z := applyCheck pass77 mark
#print axioms donor77
end C24Far
