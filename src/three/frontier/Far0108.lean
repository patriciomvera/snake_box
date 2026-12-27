import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p108_0 : List Key := [(264980449488573579, 0, 12, 45)]
theorem checked108_0 : p108_0.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
def p108_1 : List Key := [(264980449488573579, 0, 45, 12)]
theorem checked108_1 : p108_1.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
def p108_2 : List Key := [(264980449488573579, 12, 0, 36)]
theorem checked108_2 : p108_2.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
def p108_3 : List Key := [(264980449488573579, 12, 36, 0)]
theorem checked108_3 : p108_3.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
def p108_4 : List Key := [(264980449488573579, 36, 12, 45)]
theorem checked108_4 : p108_4.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
def p108_5 : List Key := [(264980449488573579, 36, 45, 12)]
theorem checked108_5 : p108_5.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
def p108_6 : List Key := [(264980449488573579, 45, 0, 36)]
theorem checked108_6 : p108_6.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
def p108_7 : List Key := [(264980449488573579, 45, 36, 0)]
theorem checked108_7 : p108_7.all (fun (_,x,y,z) => !possible 264980449488573579 x y z) = true := by decide +kernel
theorem pass108 : accepted 264980449488573579 75112736916619 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 264980449488573579 75112736916619 = p108_0 ++ p108_1 ++ p108_2 ++ p108_3 ++ p108_4 ++ p108_5 ++ p108_6 ++ p108_7 from by decide +kernel]
  simp only [List.all_append,checked108_0,checked108_1,checked108_2,checked108_3,checked108_4,checked108_5,checked108_6,checked108_7,Bool.and_self]
theorem donor108 {s x y z : Nat} (mark : Marked 24 s 264980449488573579 x y z) :
    LightExcluded s 24 264980449488573579 x y z := applyCheck pass108 mark
#print axioms donor108
end C24Far
