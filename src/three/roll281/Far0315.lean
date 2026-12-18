import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p315_0 : List Key := [(4056365868908594315, 0, 20, 34)]
theorem checked315_0 : p315_0.all (fun (_,x,y,z) => !possible 4056365868908594315 x y z) = true := by decide +kernel
def p315_1 : List Key := [(4056365868908594315, 0, 34, 20)]
theorem checked315_1 : p315_1.all (fun (_,x,y,z) => !possible 4056365868908594315 x y z) = true := by decide +kernel
def p315_2 : List Key := [(4056365868908594315, 20, 0, 48)]
theorem checked315_2 : p315_2.all (fun (_,x,y,z) => !possible 4056365868908594315 x y z) = true := by decide +kernel
def p315_3 : List Key := [(4056365868908594315, 20, 48, 0)]
theorem checked315_3 : p315_3.all (fun (_,x,y,z) => !possible 4056365868908594315 x y z) = true := by decide +kernel
def p315_4 : List Key := [(4056365868908594315, 34, 0, 48)]
theorem checked315_4 : p315_4.all (fun (_,x,y,z) => !possible 4056365868908594315 x y z) = true := by decide +kernel
def p315_5 : List Key := [(4056365868908594315, 34, 48, 0)]
theorem checked315_5 : p315_5.all (fun (_,x,y,z) => !possible 4056365868908594315 x y z) = true := by decide +kernel
def p315_6 : List Key := [(4056365868908594315, 48, 20, 34), (4056365868908594315, 48, 34, 20)]
theorem checked315_6 : p315_6.all (fun (_,x,y,z) => !possible 4056365868908594315 x y z) = true := by decide +kernel
theorem pass315 : accepted 4056365868908594315 4038351178336093323 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 4056365868908594315 4038351178336093323 = p315_0 ++ p315_1 ++ p315_2 ++ p315_3 ++ p315_4 ++ p315_5 ++ p315_6 from by decide +kernel]
  simp only [List.all_append,checked315_0,checked315_1,checked315_2,checked315_3,checked315_4,checked315_5,checked315_6,Bool.and_self]
theorem donor315 {s x y z : Nat} (mark : Marked 24 s 4056365868908594315 x y z) :
    LightExcluded s 24 4056365868908594315 x y z := applyCheck pass315 mark
#print axioms donor315
end C24Far
