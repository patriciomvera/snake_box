import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p282_0 : List Key := [(2925412675695726731, 0, 22, 55)]
theorem checked282_0 : p282_0.all (fun (_,x,y,z) => !possible 2925412675695726731 x y z) = true := by decide +kernel
def p282_1 : List Key := [(2925412675695726731, 0, 55, 22)]
theorem checked282_1 : p282_1.all (fun (_,x,y,z) => !possible 2925412675695726731 x y z) = true := by decide +kernel
def p282_2 : List Key := [(2925412675695726731, 22, 0, 48), (2925412675695726731, 22, 48, 0)]
theorem checked282_2 : p282_2.all (fun (_,x,y,z) => !possible 2925412675695726731 x y z) = true := by decide +kernel
def p282_3 : List Key := [(2925412675695726731, 48, 22, 55), (2925412675695726731, 48, 55, 22)]
theorem checked282_3 : p282_3.all (fun (_,x,y,z) => !possible 2925412675695726731 x y z) = true := by decide +kernel
def p282_4 : List Key := [(2925412675695726731, 55, 0, 48), (2925412675695726731, 55, 48, 0)]
theorem checked282_4 : p282_4.all (fun (_,x,y,z) => !possible 2925412675695726731 x y z) = true := by decide +kernel
theorem pass282 : accepted 2925412675695726731 2310671326353870987 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 2925412675695726731 2310671326353870987 = p282_0 ++ p282_1 ++ p282_2 ++ p282_3 ++ p282_4 from by decide +kernel]
  simp only [List.all_append,checked282_0,checked282_1,checked282_2,checked282_3,checked282_4,Bool.and_self]
theorem donor282 {s x y z : Nat} (mark : Marked 24 s 2925412675695726731 x y z) :
    LightExcluded s 24 2925412675695726731 x y z := applyCheck pass282 mark
#print axioms donor282
end C24Far
