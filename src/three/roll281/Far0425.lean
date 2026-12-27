import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p425_0 : List Key := [(5306730681044607115, 0, 55, 62)]
theorem checked425_0 : p425_0.all (fun (_,x,y,z) => !possible 5306730681044607115 x y z) = true := by decide +kernel
def p425_1 : List Key := [(5306730681044607115, 0, 62, 55), (5306730681044607115, 20, 55, 62)]
theorem checked425_1 : p425_1.all (fun (_,x,y,z) => !possible 5306730681044607115 x y z) = true := by decide +kernel
def p425_2 : List Key := [(5306730681044607115, 20, 62, 55), (5306730681044607115, 55, 0, 20)]
theorem checked425_2 : p425_2.all (fun (_,x,y,z) => !possible 5306730681044607115 x y z) = true := by decide +kernel
def p425_3 : List Key := [(5306730681044607115, 55, 20, 0)]
theorem checked425_3 : p425_3.all (fun (_,x,y,z) => !possible 5306730681044607115 x y z) = true := by decide +kernel
def p425_4 : List Key := [(5306730681044607115, 62, 0, 20)]
theorem checked425_4 : p425_4.all (fun (_,x,y,z) => !possible 5306730681044607115 x y z) = true := by decide +kernel
def p425_5 : List Key := [(5306730681044607115, 62, 20, 0)]
theorem checked425_5 : p425_5.all (fun (_,x,y,z) => !possible 5306730681044607115 x y z) = true := by decide +kernel
theorem pass425 : accepted 5306730681044607115 649937816562999435 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5306730681044607115 649937816562999435 = p425_0 ++ p425_1 ++ p425_2 ++ p425_3 ++ p425_4 ++ p425_5 from by decide +kernel]
  simp only [List.all_append,checked425_0,checked425_1,checked425_2,checked425_3,checked425_4,checked425_5,Bool.and_self]
theorem donor425 {s x y z : Nat} (mark : Marked 24 s 5306730681044607115 x y z) :
    LightExcluded s 24 5306730681044607115 x y z := applyCheck pass425 mark
#print axioms donor425
end C24Far
