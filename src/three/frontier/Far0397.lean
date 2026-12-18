import Fast24
namespace C24Far
open C3Rows SnakeCross3PortColor C3Sat C3Extra
set_option maxRecDepth 40000
set_option maxHeartbeats 600000000
def p397_0 : List Key := [(5272109259076969611, 0, 56, 62)]
theorem checked397_0 : p397_0.all (fun (_,x,y,z) => !possible 5272109259076969611 x y z) = true := by decide +kernel
def p397_1 : List Key := [(5272109259076969611, 0, 62, 56)]
theorem checked397_1 : p397_1.all (fun (_,x,y,z) => !possible 5272109259076969611 x y z) = true := by decide +kernel
def p397_2 : List Key := [(5272109259076969611, 10, 56, 62)]
theorem checked397_2 : p397_2.all (fun (_,x,y,z) => !possible 5272109259076969611 x y z) = true := by decide +kernel
def p397_3 : List Key := [(5272109259076969611, 10, 62, 56)]
theorem checked397_3 : p397_3.all (fun (_,x,y,z) => !possible 5272109259076969611 x y z) = true := by decide +kernel
def p397_4 : List Key := [(5272109259076969611, 56, 0, 10), (5272109259076969611, 56, 10, 0)]
theorem checked397_4 : p397_4.all (fun (_,x,y,z) => !possible 5272109259076969611 x y z) = true := by decide +kernel
def p397_5 : List Key := [(5272109259076969611, 62, 0, 10), (5272109259076969611, 62, 10, 0)]
theorem checked397_5 : p397_5.all (fun (_,x,y,z) => !possible 5272109259076969611 x y z) = true := by decide +kernel
theorem pass397 : accepted 5272109259076969611 877962379 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  rw [show live 5272109259076969611 877962379 = p397_0 ++ p397_1 ++ p397_2 ++ p397_3 ++ p397_4 ++ p397_5 from by decide +kernel]
  simp only [List.all_append,checked397_0,checked397_1,checked397_2,checked397_3,checked397_4,checked397_5,Bool.and_self]
theorem donor397 {s x y z : Nat} (mark : Marked 24 s 5272109259076969611 x y z) :
    LightExcluded s 24 5272109259076969611 x y z := applyCheck pass397 mark
#print axioms donor397
end C24Far
