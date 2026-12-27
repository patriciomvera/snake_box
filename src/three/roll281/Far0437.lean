import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p437_0 : List Key := [(5307847785160417419, 0, 41, 48)]
theorem checked437_0 : p437_0.all (fun (_,x,y,z) => !possible 5307847785160417419 x y z) = true := by decide +kernel
def p437_1 : List Key := [(5307847785160417419, 0, 48, 41), (5307847785160417419, 41, 0, 62), (5307847785160417419, 41, 62, 0)]
theorem checked437_1 : p437_1.all (fun (_,x,y,z) => !possible 5307847785160417419 x y z) = true := by decide +kernel
def p437_2 : List Key := [(5307847785160417419, 48, 0, 62)]
theorem checked437_2 : p437_2.all (fun (_,x,y,z) => !possible 5307847785160417419 x y z) = true := by decide +kernel
def p437_3 : List Key := [(5307847785160417419, 48, 62, 0), (5307847785160417419, 62, 41, 48)]
theorem checked437_3 : p437_3.all (fun (_,x,y,z) => !possible 5307847785160417419 x y z) = true := by decide +kernel
def p437_4 : List Key := [(5307847785160417419, 62, 48, 41)]
theorem checked437_4 : p437_4.all (fun (_,x,y,z) => !possible 5307847785160417419 x y z) = true := by decide +kernel
theorem pass437 : accepted 5307847785160417419 5235505417610895499 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5307847785160417419 5235505417610895499 = p437_0 ++ p437_1 ++ p437_2 ++ p437_3 ++ p437_4 from by decide +kernel]
  simp only [List.all_append,checked437_0,checked437_1,checked437_2,checked437_3,checked437_4,Bool.and_self]
theorem donor437 {s x y z : Nat} (mark : Marked 24 s 5307847785160417419 x y z) :
    LightExcluded s 24 5307847785160417419 x y z := applyCheck pass437 mark
#print axioms donor437
end C24Far
