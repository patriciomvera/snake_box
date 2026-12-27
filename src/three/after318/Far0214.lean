import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p214_0 : List Key := [(1282151711169881227, 0, 27, 41), (1282151711169881227, 0, 41, 27), (1282151711169881227, 27, 0, 37), (1282151711169881227, 27, 37, 0), (1282151711169881227, 37, 27, 41)]
theorem checked214_0 : p214_0.all (fun (_,x,y,z) => !possible 1282151711169881227 x y z) = true := by decide +kernel
def p214_1 : List Key := [(1282151711169881227, 37, 41, 27), (1282151711169881227, 41, 0, 37), (1282151711169881227, 41, 37, 0)]
theorem checked214_1 : p214_1.all (fun (_,x,y,z) => !possible 1282151711169881227 x y z) = true := by decide +kernel
theorem pass214 : accepted 1282151711169881227 1282136317805764747 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 1282151711169881227 1282136317805764747 = p214_0 ++ p214_1 from by decide +kernel]
  simp only [List.all_append,checked214_0,checked214_1,Bool.and_self]
theorem donor214 {s x y z : Nat} (mark : Marked 24 s 1282151711169881227 x y z) :
    LightExcluded s 24 1282151711169881227 x y z := applyCheck pass214 mark
#print axioms donor214
end C24Far
